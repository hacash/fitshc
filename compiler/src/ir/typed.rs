//! Typed FitIR operations. Parsing fixes evaluation order and reserves temporary
//! slots, while the two code generators share a lazy, immutable stack expansion.
//! Keeping the original operands also lets the source printer ignore that expansion.
use super::*;
use crate::rt::ValueTy;
use std::{cell::OnceCell, ops::Range, rc::Rc};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardSite {
    Entry,
    Exit,
    Cast,
    Erase,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeSource {
    Known,
    CheckBytes,
    Freeze { check_size: bool },
}

#[derive(Debug)]
pub struct GuardPlan {
    pub value: Box<FitIR>,
    pub target: L1Ty,
    pub site: GuardSite,
    pub strength: AsDecodeStrength,
    pub source: DecodeSource,
}

impl GuardPlan {
    /// Assign slots in source order even though expansion runs much later.
    #[cfg(feature = "syntax")]
    fn temporaries(&self) -> u8 {
        let walk = |elem: &ContainerElemTy| {
            if matches!(elem, ContainerElemTy::Struct(s) if !s.is_fixed()) {
                3
            } else {
                0
            }
        };
        match &self.target {
            L1Ty::Struct(schema) if !schema.is_fixed() => {
                let freeze = u8::from(matches!(self.source, DecodeSource::Freeze { .. }));
                freeze
                    + match (self.strength, self.site) {
                        (AsDecodeStrength::Retype, _) => 0,
                        (_, GuardSite::Entry) => 2,
                        _ => 3,
                    }
            }
            L1Ty::List(elem) => 2 + walk(elem),
            L1Ty::Map(key, val) => 5 + walk(key) + walk(val),
            _ => 0,
        }
    }
}

#[derive(Debug)]
pub enum TypedOp {
    Retype(Box<FitIR>),
    Construct {
        schema: Rc<StructSchema>,
        fields: Vec<Box<FitIR>>,
        reference: bool,
        check_size: bool,
    },
    Guard(GuardPlan),
    FrameRead(FrameRead),
    FieldWrite(FieldWrite),
}

/// Runtime validation requested for a struct conversion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsDecodeStrength {
    /// the decode emits ZERO instructions — the target type attaches to
    /// the sideband only (field-layout lowering still depends on it). Pure
    /// user self-reliance.
    Retype,
    /// source-type prefix (`TIS Bytes`) for non-known sources + the
    /// structural skeleton (fixed `SIZE == W`; varlen frame walk + strict
    /// total consumption + total <= 255). No field-level semantics.
    Skeleton,
    /// L2+: full sequence (skeleton + address eager CTO + bool
    /// normalization). Constant within the L2+ domain (ruling III-5: the
    /// explicit-guard cross-level stability promise holds from L2 up).
    Full,
}

/// Bindings can share source operands. Each use needs its own expansion:
/// RV64 keys occurrence-specific facts, such as possible nil, by node address.
#[derive(Debug)]
pub struct TypedOperand {
    operation: Rc<TypedOp>,
    temps: Range<u8>,
    lowered: OnceCell<Box<FitIR>>,
}

impl Clone for TypedOperand {
    fn clone(&self) -> Self {
        Self {
            operation: self.operation.clone(),
            temps: self.temps.clone(),
            lowered: OnceCell::new(),
        }
    }
}

impl TypedOperand {
    pub(crate) fn new(operation: TypedOp, temps: Range<u8>) -> Self {
        Self {
            operation: Rc::new(operation),
            temps,
            lowered: OnceCell::new(),
        }
    }

    pub fn operation(&self) -> &TypedOp {
        &self.operation
    }

    pub(super) fn opcode(&self) -> u8 {
        use Bytecode::*;
        match self.operation() {
            TypedOp::Retype(n) => n.bytecode(),
            TypedOp::Construct {
                schema,
                reference: false,
                fields,
                ..
            } if schema.is_fixed() && fields.len() == 1 => CBYTES as u8,
            TypedOp::Guard(plan) if plan.strength == AsDecodeStrength::Retype => {
                if matches!(plan.source, DecodeSource::Freeze { .. }) {
                    if matches!(&plan.target, L1Ty::Struct(s) if s.is_fixed()) {
                        ITEMCAT as u8
                    } else {
                        IRLIST as u8
                    }
                } else {
                    plan.value.bytecode()
                }
            }
            _ => IRLIST as u8,
        }
    }
}

impl std::ops::Deref for TypedOperand {
    type Target = FitIR;
    fn deref(&self) -> &FitIR {
        self.lowered.get_or_init(|| {
            let mut emit = Expand {
                slots: self.temps.clone(),
            };
            let tree = match self.operation() {
                TypedOp::Construct {
                    schema,
                    fields,
                    reference,
                    check_size,
                } => construct(schema, fields, *reference, *check_size),
                TypedOp::Guard(plan) => emit.guard(plan),
                TypedOp::FrameRead(read) => emit.frame_read(read),
                TypedOp::FieldWrite(write) => emit.field_write(write),
                TypedOp::Retype(n) => n.clone(),
            };
            debug_assert!(emit.slots.is_empty());
            tree
        })
    }
}

impl AsRef<FitIR> for TypedOperand {
    fn as_ref(&self) -> &FitIR {
        self
    }
}

fn sequence(subs: Vec<Box<FitIR>>) -> Box<FitIR> {
    IRNodeArray {
        inst: Bytecode::IRLIST,
        subs,
    }
    .boxed()
}

fn frame_bytes(subs: &mut Vec<Box<FitIR>>) {
    use Bytecode::*;
    subs.push(push_inst(DUP));
    subs.push(push_single(SIZE, push_empty()));
    subs.push(push_single(CU8, push_empty()));
    subs.push(push_inst(SWAP));
    subs.push(push_inst(CAT));
}

fn assert_size(subs: &mut Vec<Box<FitIR>>) {
    use Bytecode::*;
    subs.push(push_inst(DUP));
    subs.push(push_single(SIZE, push_empty()));
    subs.push(push_num(255));
    subs.push(stack_compare(LE));
    subs.push(push_single_noret(AST, push_empty()));
}

fn construct(
    schema: &StructSchema,
    fields: &[Box<FitIR>],
    reference: bool,
    check_size: bool,
) -> Box<FitIR> {
    use Bytecode::*;
    if !reference && schema.is_fixed() && fields.len() == 1 {
        return push_single(CBYTES, fields[0].clone());
    }
    let mut subs = Vec::new();
    for (field, node) in schema.fields.iter().zip(fields) {
        subs.push(node.clone());
        if !reference && field.ty == StructFieldTy::Scalar(ValueTy::Bytes) {
            frame_bytes(&mut subs);
        }
    }
    subs.push(push_num(fields.len() as u128));
    subs.push(push_inst(PACKLIST));
    if !reference {
        subs.push(push_inst(ITEMCAT));
        if !schema.is_fixed() && check_size {
            assert_size(&mut subs);
        }
    }
    sequence(subs)
}

struct Expand {
    slots: Range<u8>,
}

impl Expand {
    fn temp(&mut self) -> u8 {
        self.slots
            .next()
            .expect("guard scratch reserved by the parser")
    }

    fn guard(&mut self, plan: &GuardPlan) -> Box<FitIR> {
        use Bytecode::*;
        let entry = plan.site == GuardSite::Entry;
        let mut value = plan.value.clone();
        if let DecodeSource::Freeze { check_size } = plan.source {
            let L1Ty::Struct(schema) = &plan.target else {
                unreachable!()
            };
            value = self.freeze(value, schema, check_size);
        }
        if plan.strength == AsDecodeStrength::Retype {
            return value;
        }
        let mut subs = Vec::new();
        match &plan.target {
            L1Ty::Struct(schema) => {
                if entry && !schema.is_fixed() {
                    // Variable entry values already live in their own slot.
                    self.value_steps(schema, &mut subs, plan.strength, Some(&value));
                } else {
                    subs.push(value);
                    if plan.source == DecodeSource::CheckBytes {
                        assert_bytes(&mut subs);
                    }
                    self.value_steps(schema, &mut subs, plan.strength, None);
                    if entry {
                        subs.push(push_inst_noret(POP));
                    }
                }
            }
            L1Ty::RefStruct(schema) => {
                subs.push(value);
                self.reference_steps(schema, &mut subs, plan.strength);
                if entry {
                    subs.push(push_inst_noret(POP));
                }
            }
            L1Ty::List(_) | L1Ty::Map(_, _) => {
                self.container(value, &plan.target, !entry, &mut subs)
            }
            _ => unreachable!("only struct and container guards are planned"),
        }
        sequence(subs)
    }

    fn freeze(&mut self, src: Box<FitIR>, schema: &StructSchema, check_size: bool) -> Box<FitIR> {
        use Bytecode::*;
        if schema.is_fixed() {
            return push_single(ITEMCAT, src);
        }
        let tmp = self.temp();
        let mut subs = vec![src, push_single_p1(PUT, tmp, push_empty())];
        // The value layout groups fixed fields before variable fields.
        for variable in [false, true] {
            for (idx, field) in schema.fields.iter().enumerate() {
                if (field.ty == StructFieldTy::Scalar(ValueTy::Bytes)) != variable {
                    continue;
                }
                subs.push(push_local_get(tmp, String::new()));
                subs.push(push_num(idx as u128));
                subs.push(push_inst(ITEMGET));
                if variable {
                    frame_bytes(&mut subs);
                }
            }
        }
        if schema.fields.len() > 1 {
            subs.push(push_num(schema.fields.len() as u128));
            subs.push(push_inst(PACKLIST));
            subs.push(push_inst(ITEMCAT));
        }
        if check_size {
            assert_size(&mut subs);
        }
        sequence(subs)
    }

    fn reference_steps(
        &mut self,
        schema: &StructSchema,
        subs: &mut Vec<Box<FitIR>>,
        strength: AsDecodeStrength,
    ) {
        use Bytecode::*;
        subs.push(push_inst(DUP));
        subs.push(push_single(TLIST, push_empty()));
        subs.push(push_single_noret(AST, push_empty()));
        subs.push(push_inst(DUP));
        subs.push(push_single(LENGTH, push_empty()));
        subs.push(push_num(schema.fields.len() as u128));
        subs.push(stack_compare(EQ));
        subs.push(push_single_noret(AST, push_empty()));
        if strength != AsDecodeStrength::Full {
            return;
        }
        for (idx, f) in schema.fields.iter().enumerate() {
            subs.push(push_inst(DUP));
            subs.push(push_num(idx as u128));
            subs.push(push_inst(ITEMGET));
            match &f.ty {
                StructFieldTy::Scalar(vt) => {
                    subs.push(push_single_p1_hr(true, TIS, *vt as u8, push_empty()));
                    subs.push(push_single_noret(AST, push_empty()));
                }
                StructFieldTy::Nested(_) => {
                    assert_bytes(subs);
                    if let Some(nested) = schema.nested_field(&f.name) {
                        debug_assert!(nested.schema.is_fixed());
                        self.value_steps(&nested.schema, subs, AsDecodeStrength::Full, None);
                    }
                    subs.push(push_inst_noret(POP));
                }
            }
        }
    }

    fn value_steps(
        &mut self,
        schema: &StructSchema,
        subs: &mut Vec<Box<FitIR>>,
        strength: AsDecodeStrength,
        entry: Option<&FitIR>,
    ) {
        use Bytecode::*;
        let leaves = match &schema.layout {
            StructLayout::Fixed { size, leaves } => {
                subs.push(push_inst(DUP));
                subs.push(push_single(SIZE, push_empty()));
                subs.push(push_num(*size as u128));
                subs.push(stack_compare(EQ));
                subs.push(push_single_noret(AST, push_empty()));
                leaves
            }
            StructLayout::Varlen { head, leaves, vars } => {
                // Frame walk: cursor in a temp slot; per frame:
                // readable len8 (cur < total), fitting data
                // (len < total - cur), strict total consumption at the end.
                //
                // C1 (U8 single-width cursor domain): the comparisons
                // are shaped so NO intermediate can overflow U8 on hostile
                // input — every malformed frame fails as an `AST` decode
                // failure, never an Arithmetic fault:
                //   - `cur < SIZE` (LT is a width-agnostic u128 compare)
                //     replaces `SIZE >= cur + 1`, whose `+1` overflowed U8 at
                //     cur == 255;
                //   - `flen < SIZE - cur` (SUB is safe under the walk
                //     invariant cur <= SIZE) replaces
                //     `SIZE >= cur + 1 + flen`, whose intermediate exceeded
                //     U8 on oversized len8 bytes;
                //   - the cursor advance runs only after the fit assert
                //     passed, so `cur + 1 + flen <= SIZE <= 255` holds then.
                let head = *head as u128;

                let get = if let Some(source) = entry {
                    source.clone().boxed()
                } else {
                    let buf = self.temp();
                    subs.push(push_inst(DUP));
                    subs.push(push_single_p1(PUT, buf, push_empty()));
                    push_local_get(buf, String::new())
                };
                let cur = self.temp();
                let flen = self.temp();
                // Fixed-head presence: total >= head. MIN R3:
                // with no fixed-width prefix fields (head == 0) the assert is
                // a compile-time proven tautology (SIZE is unsigned) — never
                // emitted; head > 0 keeps the semantic check.
                if head > 0 {
                    subs.push(get.clone());
                    subs.push(push_single(SIZE, push_empty()));
                    subs.push(push_num(head));
                    subs.push(stack_compare(GE));
                    subs.push(push_single_noret(AST, push_empty()));
                }
                // Total length <= 255 (C1/D2-a, plan §8.4): at the
                // decode side this check is semantically required — it
                // rejects out-of-bound input and pins the value-form
                // invariant (MIN criterion ②, not a redundancy) — and it is
                // load-bearing for the U8 walk arithmetic below.
                subs.push(get.clone());
                subs.push(push_single(SIZE, push_empty()));
                subs.push(push_num(255));
                subs.push(stack_compare(LE));
                subs.push(push_single_noret(AST, push_empty()));
                // Single U8 cursor domain.
                subs.push(push_num(head));
                subs.push(push_single_p1(PUT, cur, push_empty()));
                for _v in vars {
                    // len8 readable: cur < SIZE (no `+1` in the U8 domain).
                    subs.push(push_local_get(cur, String::new()));
                    subs.push(get.clone());
                    subs.push(push_single(SIZE, push_empty()));
                    subs.push(stack_compare(LT));
                    subs.push(push_single_noret(AST, push_empty()));
                    // Read the length byte (cur < SIZE just asserted).
                    subs.push(get.clone());
                    subs.push(push_local_get(cur, String::new()));
                    subs.push(push_inst(BYTE));
                    subs.push(push_single_p1(PUT, flen, push_empty()));
                    // Data fits: len < SIZE - cur (strict; the subtraction
                    // cannot underflow because the walk keeps cur <= SIZE).
                    subs.push(push_local_get(flen, String::new()));
                    subs.push(get.clone());
                    subs.push(push_single(SIZE, push_empty()));
                    subs.push(push_local_get(cur, String::new()));
                    subs.push(push_inst(SUB));
                    subs.push(stack_compare(LT));
                    subs.push(push_single_noret(AST, push_empty()));
                    // Advance: cur += 1 + len (safe: the fit assert above
                    // proved cur + 1 + len <= SIZE <= 255).
                    subs.push(push_local_get(cur, String::new()));
                    subs.push(push_num(1));
                    subs.push(push_inst(ADD));
                    subs.push(push_local_get(flen, String::new()));
                    subs.push(push_inst(ADD));
                    subs.push(push_single_p1(PUT, cur, push_empty()));
                }
                // Strict total consumption: cur == SIZE.
                subs.push(get.clone());
                subs.push(push_single(SIZE, push_empty()));
                subs.push(push_local_get(cur, String::new()));
                subs.push(stack_compare(EQ));
                subs.push(push_single_noret(AST, push_empty()));

                leaves
            }
        };
        if strength != AsDecodeStrength::Full {
            return;
        }
        // Variable-length entry guards consume every intermediate value.
        // Reload their argument slot for each leaf. Fixed entries, casts,
        // exits and container walks keep the checked value on the stack.
        let cut = |subs: &mut Vec<Box<FitIR>>, leaf: &FlatLeaf| {
            subs.push(entry.map_or_else(|| push_inst(DUP), |n| n.clone().boxed()));
            subs.push(push_num(leaf.offset as u128));
            subs.push(push_num(leaf.size as u128));
            subs.push(push_inst(CUT));
        };
        // Preserve fault order, including nested fields at flattened offsets.
        for leaf in leaves.iter().filter(|l| l.ty == ValueTy::Address) {
            cut(subs, leaf);
            subs.push(push_single_p1_hr(
                true,
                CTO,
                ValueTy::Address as u8,
                push_empty(),
            ));
            subs.push(push_inst_noret(POP));
        }
        for leaf in leaves.iter().filter(|l| l.ty == ValueTy::Bool) {
            cut(subs, leaf);
            subs.push(push_num(0));
            subs.push(push_inst(BYTE));
            subs.push(push_num(1));
            subs.push(stack_compare(LE));
            subs.push(push_single_noret(AST, push_empty()));
        }
    }

    fn container(&mut self, src: Box<FitIR>, l1: &L1Ty, keep: bool, subs: &mut Vec<Box<FitIR>>) {
        use Bytecode::*;
        let tmp = self.temp();
        subs.push(src);
        if keep {
            // Exit side: the walked value IS the return value — keep one
            // copy on the stack under the walk's temp copy.
            subs.push(push_inst(DUP));
        }
        subs.push(push_single_p1(PUT, tmp, push_empty()));
        match l1 {
            L1Ty::List(elem) => {
                // The wire Compo could carry a map where a list was
                // declared — assert the shape first.
                subs.push(push_local_get(tmp, String::new()));
                subs.push(push_single(TLIST, push_empty()));
                subs.push(push_single_noret(AST, push_empty()));
                self.index_walk(subs, tmp, elem, false);
            }
            L1Ty::Map(k, v) => {
                subs.push(push_local_get(tmp, String::new()));
                subs.push(push_single(TMAP, push_empty()));
                subs.push(push_single_noret(AST, push_empty()));
                // keys are declared contract too. The KEYS projection
                // yields the map's CANONICAL KEY BYTES (Value::Bytes — the
                // `extract_key_bytes` normalization), so the key side checks
                // the declared key SHAPE over those bytes (see
                // `key_shape`); the value side checks the
                // declared value TYPE over the original typed values.
                let kl = self.temp();
                subs.push(push_local_get(tmp, String::new()));
                subs.push(push_single(KEYS, push_empty()));
                subs.push(push_single_p1(PUT, kl, push_empty()));
                self.index_walk(subs, kl, k, true);
                let vl = self.temp();
                subs.push(push_local_get(tmp, String::new()));
                subs.push(push_single(VALUES, push_empty()));
                subs.push(push_single_p1(PUT, vl, push_empty()));
                self.index_walk(subs, vl, v, false);
            }

            _ => unreachable!(),
        }
    }

    fn index_walk(
        &mut self,
        subs: &mut Vec<Box<FitIR>>,
        lst: u8,
        elem: &ContainerElemTy,
        keys: bool,
    ) {
        use Bytecode::*;
        let get_lst = || push_local_get(lst, String::new());
        let i = self.temp();
        subs.push(push_num(0));
        subs.push(push_single_p1(PUT, i, push_empty()));
        let mut cond: Vec<Box<FitIR>> = Vec::new();
        cond.push(push_local_get(i, String::new()));
        cond.push(get_lst());
        cond.push(push_single(LENGTH, push_empty()));
        cond.push(stack_compare(LT));
        // The loop body is an IRBLOCK of TWO grouped statements (the block
        // pops each child's trailing value, so every child must be
        // stack-neutral — grouping keeps the guard sequence and the
        // increment each one child).
        let mut guard_stmt: Vec<Box<FitIR>> = Vec::new();
        guard_stmt.push(get_lst());
        guard_stmt.push(push_local_get(i, String::new()));
        guard_stmt.push(push_inst(ITEMGET));

        if keys {
            self.key_shape(&mut guard_stmt, elem);
        } else {
            self.element(&mut guard_stmt, elem);
        }
        // i += 1 (after the guard passed; the loop re-asserts the bound).
        let mut step_stmt: Vec<Box<FitIR>> = Vec::new();
        step_stmt.push(push_local_get(i, String::new()));
        step_stmt.push(push_num(1));
        step_stmt.push(push_inst(ADD));
        step_stmt.push(push_single_p1(PUT, i, push_empty()));
        let body: Vec<Box<FitIR>> = vec![sequence(guard_stmt), sequence(step_stmt)];
        subs.push(push_double_box(
            IRWHILE,
            sequence(cond),
            IRNodeArray {
                inst: IRBLOCK,
                subs: body,
            }
            .boxed(),
        ));
    }

    fn key_shape(&mut self, guard_stmt: &mut Vec<Box<FitIR>>, key: &ContainerElemTy) {
        use Bytecode::*;
        // Canonical key bytes shape checks (see the walk caller for why
        // this is not a `TIS`):
        //   uint K   — minimal big-endian bytes never exceed K's width (a
        //              wider key byte blob cannot come from the declared
        //              uint; the U8(5) ≡ U64(5) width-mangle inside the
        //              width bound is unobservable here — registered as
        //              the key walk's reachability limit, D5-a);
        //   Address  — exactly 21 bytes + version-byte CTO;
        //   Bytes K  — non-empty (the extract-time law re-pinned);
        //   struct K — unreachable (D9 forbids struct keys); the
        //              full value decode arm stays for exhaustiveness.
        match key {
            ContainerElemTy::Scalar(ty) if ty.is_uint() => {
                let width = u128::from(ty.uint_bits().unwrap() / 8);
                guard_stmt.push(push_inst(DUP));
                guard_stmt.push(push_single(SIZE, push_empty()));
                guard_stmt.push(push_num(width));
                guard_stmt.push(stack_compare(LE));
                guard_stmt.push(push_single_noret(AST, push_empty()));
            }
            ContainerElemTy::Scalar(ValueTy::Address) => {
                guard_stmt.push(push_inst(DUP));
                guard_stmt.push(push_single(SIZE, push_empty()));
                guard_stmt.push(push_num(21));
                guard_stmt.push(stack_compare(EQ));
                guard_stmt.push(push_single_noret(AST, push_empty()));
                guard_stmt.push(push_inst(DUP));
                guard_stmt.push(push_num(0));
                guard_stmt.push(push_num(21));
                guard_stmt.push(push_inst(CUT));
                guard_stmt.push(push_single_p1_hr(
                    true,
                    CTO,
                    ValueTy::Address as u8,
                    push_empty(),
                ));
                guard_stmt.push(push_inst_noret(POP));
            }
            ContainerElemTy::Scalar(ValueTy::Bytes) => {
                guard_stmt.push(push_inst(DUP));
                guard_stmt.push(push_single(SIZE, push_empty()));
                guard_stmt.push(push_num(0));
                guard_stmt.push(push_inst(GT));
                guard_stmt.push(push_single_noret(AST, push_empty()));
            }

            ContainerElemTy::Struct(_) => return self.element(guard_stmt, key),
            ContainerElemTy::Scalar(_) => {
                // Bool/Nil keys are grammar-rejected — nothing to
                // check; the arm exists for exhaustiveness only.
            }
        }
        // The guard consumed its own DUP copies; the walked key stays on
        // the stack — drop it (walk-only).
        guard_stmt.push(push_inst_noret(POP));
    }

    fn element(&mut self, subs: &mut Vec<Box<FitIR>>, elem: &ContainerElemTy) {
        use Bytecode::*;
        match elem {
            ContainerElemTy::Scalar(vt) => {
                subs.push(push_single_p1_hr(true, TIS, *vt as u8, push_empty()));
                subs.push(push_single_noret(AST, push_empty()));
            }
            ContainerElemTy::Struct(schema) => {
                assert_bytes(subs);
                self.value_steps(schema, subs, AsDecodeStrength::Full, None);
                subs.push(push_inst_noret(POP));
            }
        }
    }
}

fn assert_bytes(subs: &mut Vec<Box<FitIR>>) {
    use Bytecode::*;
    subs.push(push_inst(DUP));
    subs.push(push_single_p1_hr(
        true,
        TIS,
        ValueTy::Bytes as u8,
        push_empty(),
    ));
    subs.push(push_single_noret(AST, push_empty()));
}

fn stack_compare(inst: Bytecode) -> Box<FitIR> {
    boxed(IRNodeDouble {
        hrtv: true,
        inst,
        subx: push_empty(),
        suby: push_empty(),
    })
}

mod fields;
pub use fields::*;

pub(crate) fn cast_opcode(target_ty: ValueTy) -> Option<Bytecode> {
    use Bytecode::*;
    Some(match target_ty {
        ValueTy::U8 => CU8,
        ValueTy::U16 => CU16,
        ValueTy::U32 => CU32,
        ValueTy::U64 => CU64,
        ValueTy::U128 => CU128,
        ValueTy::Bytes => CBYTES,
        _ => return None,
    })
}

impl TypedOp {
    #[cfg(feature = "syntax")]
    pub(crate) fn temporaries(&self) -> u8 {
        match self {
            Self::Guard(plan) => plan.temporaries(),
            Self::FrameRead(read) => {
                if read.index == 0 {
                    2
                } else {
                    4
                }
            }
            Self::FieldWrite(write) if write.variable => {
                if matches!(write.place, FieldPlace::Item { .. }) {
                    7
                } else {
                    4
                }
            }
            _ => 0,
        }
    }
}
