//! Typed FitIR operations. Parsing fixes evaluation order and reserves temporary
//! slots, while the two code generators share a lazy, immutable stack expansion.
//! Keeping the original operands also lets the source printer ignore that expansion.
use super::*;
use crate::rt::ValueTy;
use std::{cell::OnceCell, ops::Range};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardSite {
    /// Only carry a static type, with no runtime conversion.
    Binding,
    /// An explicit local declaration supplies the initializer's type.
    /// This pins the local even when its literal has no type of its own.
    Local,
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

#[derive(Debug, Clone)]
pub struct Convert<X = FitExt> {
    pub(crate) l1: L1Ty,
    pub(crate) cache: Expansion,
    pub(crate) value: Box<IR<X>>,
    pub(crate) target: L1Ty,
    pub(crate) site: GuardSite,
    pub(crate) strength: AsDecodeStrength,
    pub(crate) source: DecodeSource,
}

impl<X> Convert<X> {
    /// Assign slots in source order even though expansion runs much later.
    #[cfg(feature = "syntax")]
    pub(crate) fn temporaries(&self) -> u8 {
        if matches!(self.site, GuardSite::Binding | GuardSite::Local) {
            return 0;
        }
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

/// Scratch slots are reserved in source order. Each occurrence has its
/// own lazy expansion because RV64 tracks facts by node address.
#[derive(Debug, Default)]
pub(crate) struct Expansion {
    pub(super) temps: Range<u8>,
    lowered: OnceCell<Box<FitIR>>,
}
impl Clone for Expansion {
    fn clone(&self) -> Self {
        Self::new(self.temps.clone())
    }
}
impl Expansion {
    pub(crate) fn new(temps: Range<u8>) -> Self {
        Self {
            temps,
            lowered: OnceCell::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Construct<X = FitExt> {
    pub(crate) l1: L1Ty,
    pub(crate) fields: Vec<Box<IR<X>>>,
    pub(crate) check_size: bool,
    pub(crate) cache: Expansion,
}
impl<X> Construct<X> {
    pub fn l1(&self) -> &L1Ty {
        &self.l1
    }
    pub fn fields(&self) -> &[Box<IR<X>>] {
        &self.fields
    }
    pub fn check_size(&self) -> bool {
        self.check_size
    }
    #[cfg(feature = "syntax")]
    pub(crate) fn new(l1: L1Ty, fields: Vec<Box<IR<X>>>, check_size: bool) -> Self {
        Self {
            l1,
            fields,
            check_size,
            cache: Expansion::default(),
        }
    }
    pub fn schema(&self) -> (&StructSchema, bool) {
        match &self.l1 {
            L1Ty::Struct(s) => (s, false),
            L1Ty::RefStruct(s) => (s, true),
            _ => unreachable!("construction requires a struct"),
        }
    }
}

impl<X> Convert<X> {
    pub fn value(&self) -> &IR<X> {
        &self.value
    }
    pub fn l1(&self) -> &L1Ty {
        &self.l1
    }
    pub fn target(&self) -> &L1Ty {
        &self.target
    }
    pub fn site(&self) -> GuardSite {
        self.site
    }
    pub fn strength(&self) -> AsDecodeStrength {
        self.strength
    }
    pub fn source(&self) -> DecodeSource {
        self.source
    }

    /// An explicit cast that changes static type only.
    #[cfg(feature = "syntax")]
    pub(crate) fn retype(value: Box<IR<X>>, l1: L1Ty) -> Self {
        Self {
            site: GuardSite::Cast,
            ..Self::new(value, l1)
        }
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn local(value: Box<IR<X>>, l1: L1Ty) -> Self {
        Self {
            site: GuardSite::Local,
            ..Self::new(value, l1)
        }
    }

    /// An implicit binding, e.g. a typed call result.
    pub fn new(value: Box<IR<X>>, l1: L1Ty) -> Self {
        Self {
            value,
            target: l1.clone(),
            l1,
            site: GuardSite::Binding,
            strength: AsDecodeStrength::Retype,
            source: DecodeSource::Known,
            cache: Expansion::default(),
        }
    }
}

/// Internal stack templates contain references to semantic inputs. The trace
/// pass sees the original occurrence, even if a synthetic instruction is
/// inserted before it, or if ITEMGET is split into receiver and key.
pub(super) type Template<'a> = IR<&'a FitIR>;

fn input(node: &FitIR) -> Box<Template<'_>> {
    IR::Ext(node).boxed()
}

fn materialize(template: &Template<'_>) -> FitIR {
    fn copy(node: &Template<'_>) -> Result<FitIR, std::convert::Infallible> {
        node.try_map_children(copy, |input| Ok((**input).clone()))
    }
    let Ok(tree) = copy(template);
    tree
}

impl FitExt {
    pub(super) fn cache(&self) -> Option<&Expansion> {
        match self {
            Self::Construct(c) => Some(&c.cache),
            Self::Convert(c) => Some(&c.cache),
            Self::FieldRead(r) => Some(&r.cache),
            Self::FieldWrite(w) => Some(&w.cache),
            Self::FieldUpdate(u) => Some(&u.cache),
            Self::ItemUpdate(_) | Self::LocalUpdate(_) => None,
        }
    }

    pub(super) fn template(&self) -> Option<Box<Template<'_>>> {
        let mut emit = Expand {
            slots: self.cache()?.temps.clone(),
        };
        let tree = match self {
            Self::Construct(c) => {
                let (schema, reference) = c.schema();
                construct(schema, &c.fields, reference, c.check_size)
            }
            Self::Convert(c) => emit.guard(c),
            Self::FieldRead(r) => emit.field_read(&r.field),
            Self::FieldWrite(w) => emit.field_write(w),
            Self::FieldUpdate(u) => emit.field_update(u),
            Self::ItemUpdate(_) | Self::LocalUpdate(_) => return None,
        };
        debug_assert!(emit.slots.is_empty());
        Some(tree)
    }

    /// Shared lazy backend view. Semantic visitors use children() instead.
    pub fn expanded(&self) -> Option<&FitIR> {
        if let Self::Convert(c) = self
            && matches!(c.site, GuardSite::Binding | GuardSite::Local)
        {
            return Some(&c.value);
        }
        let cache = self.cache()?;
        Some(
            cache
                .lowered
                .get_or_init(|| materialize(&self.template().expect("typed operation")).boxed()),
        )
    }
}

fn sequence(inst: Bytecode, subs: Vec<Box<Template<'_>>>) -> Box<Template<'_>> {
    wire::IRNodeArray { inst, subs }.boxed()
}

fn frame_bytes(subs: &mut Vec<Box<Template<'_>>>) {
    use Bytecode::*;
    subs.push(push_stack(DUP));
    subs.push(push_stack(SIZE));
    subs.push(push_stack(CU8));
    subs.push(push_stack(SWAP));
    subs.push(push_stack(CAT));
}

fn assert_size(subs: &mut Vec<Box<Template<'_>>>) {
    use Bytecode::*;
    subs.push(push_stack(DUP));
    subs.push(push_stack(SIZE));
    subs.push(wire::push_num(255));
    subs.push(push_stack(LE));
    subs.push(push_stack(AST));
}

fn construct<'a>(
    schema: &StructSchema,
    fields: &'a [Box<FitIR>],
    reference: bool,
    check_size: bool,
) -> Box<Template<'a>> {
    use Bytecode::*;
    if !reference && schema.is_fixed() && fields.len() == 1 {
        return push_single(CBYTES, input(&fields[0]));
    }
    let mut subs = Vec::new();
    for (field, node) in schema.fields.iter().zip(fields) {
        subs.push(input(node));
        if !reference && field.ty == StructFieldTy::Scalar(ValueTy::Bytes) {
            frame_bytes(&mut subs);
        }
    }
    subs.push(wire::push_num(fields.len() as u128));
    subs.push(wire::push_inst(PACKLIST));
    if !reference {
        subs.push(push_stack(ITEMCAT));
        if !schema.is_fixed() && check_size {
            assert_size(&mut subs);
        }
    }
    sequence(IRLISTR, subs)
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

    fn guard<'a>(&mut self, plan: &'a Convert) -> Box<Template<'a>> {
        use Bytecode::*;
        let entry = plan.site == GuardSite::Entry;
        let mut value = input(&plan.value);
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
                        subs.push(wire::push_inst(POP));
                    }
                }
            }
            L1Ty::RefStruct(schema) => {
                subs.push(value);
                self.reference_steps(schema, &mut subs, plan.strength);
                if entry {
                    subs.push(wire::push_inst(POP));
                }
            }
            L1Ty::List(_) | L1Ty::Map(_, _) => {
                self.container(value, &plan.target, !entry, &mut subs)
            }
            _ => unreachable!("only struct and container guards are planned"),
        }
        sequence(if entry { IRLIST } else { IRLISTR }, subs)
    }

    fn freeze<'a>(
        &mut self,
        src: Box<Template<'a>>,
        schema: &StructSchema,
        check_size: bool,
    ) -> Box<Template<'a>> {
        use Bytecode::*;
        if schema.is_fixed() {
            return push_single(ITEMCAT, src);
        }
        let tmp = self.temp();
        let mut subs = vec![src, push_stack_p1(PUT, tmp)];
        // The value layout groups fixed fields before variable fields.
        for variable in [false, true] {
            for (idx, field) in schema.fields.iter().enumerate() {
                if (field.ty == StructFieldTy::Scalar(ValueTy::Bytes)) != variable {
                    continue;
                }
                subs.push(wire::push_local_get(tmp, String::new()));
                subs.push(wire::push_num(idx as u128));
                subs.push(push_stack(ITEMGET));
                if variable {
                    frame_bytes(&mut subs);
                }
            }
        }
        if schema.fields.len() > 1 {
            subs.push(wire::push_num(schema.fields.len() as u128));
            subs.push(wire::push_inst(PACKLIST));
            subs.push(push_stack(ITEMCAT));
        }
        if check_size {
            assert_size(&mut subs);
        }
        sequence(IRLISTR, subs)
    }

    fn reference_steps(
        &mut self,
        schema: &StructSchema,
        subs: &mut Vec<Box<Template<'_>>>,
        strength: AsDecodeStrength,
    ) {
        use Bytecode::*;
        subs.push(push_stack(DUP));
        subs.push(push_stack(TLIST));
        subs.push(push_stack(AST));
        subs.push(push_stack(DUP));
        subs.push(push_stack(LENGTH));
        subs.push(wire::push_num(schema.fields.len() as u128));
        subs.push(push_stack(EQ));
        subs.push(push_stack(AST));
        if strength != AsDecodeStrength::Full {
            return;
        }
        for (idx, f) in schema.fields.iter().enumerate() {
            subs.push(push_stack(DUP));
            subs.push(wire::push_num(idx as u128));
            subs.push(push_stack(ITEMGET));
            match &f.ty {
                StructFieldTy::Scalar(vt) => {
                    subs.push(push_stack_p1(TIS, *vt as u8));
                    subs.push(push_stack(AST));
                }
                StructFieldTy::Nested(_) => {
                    assert_bytes(subs);
                    if let Some(nested) = schema.nested_field(&f.name) {
                        debug_assert!(nested.schema.is_fixed());
                        self.value_steps(&nested.schema, subs, AsDecodeStrength::Full, None);
                    }
                    subs.push(wire::push_inst(POP));
                }
            }
        }
    }

    fn value_steps<'a>(
        &mut self,
        schema: &StructSchema,
        subs: &mut Vec<Box<Template<'a>>>,
        strength: AsDecodeStrength,
        entry: Option<&Template<'a>>,
    ) {
        use Bytecode::*;
        let leaves = match &schema.layout {
            StructLayout::Fixed { size, leaves } => {
                subs.push(push_stack(DUP));
                subs.push(push_stack(SIZE));
                subs.push(wire::push_num(*size as u128));
                subs.push(push_stack(EQ));
                subs.push(push_stack(AST));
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
                    subs.push(push_stack(DUP));
                    subs.push(push_stack_p1(PUT, buf));
                    wire::push_local_get(buf, String::new())
                };
                let cur = self.temp();
                let flen = self.temp();
                // Fixed-head presence: total >= head. MIN R3:
                // with no fixed-width prefix fields (head == 0) the assert is
                // a compile-time proven tautology (SIZE is unsigned) — never
                // emitted; head > 0 keeps the semantic check.
                if head > 0 {
                    subs.push(get.clone());
                    subs.push(push_stack(SIZE));
                    subs.push(wire::push_num(head));
                    subs.push(push_stack(GE));
                    subs.push(push_stack(AST));
                }
                // Total length <= 255 (C1/D2-a, plan §8.4): at the
                // decode side this check is semantically required — it
                // rejects out-of-bound input and pins the value-form
                // invariant (MIN criterion ②, not a redundancy) — and it is
                // load-bearing for the U8 walk arithmetic below.
                subs.push(get.clone());
                subs.push(push_stack(SIZE));
                subs.push(wire::push_num(255));
                subs.push(push_stack(LE));
                subs.push(push_stack(AST));
                // Single U8 cursor domain.
                subs.push(wire::push_num(head));
                subs.push(push_stack_p1(PUT, cur));
                for _v in vars {
                    // len8 readable: cur < SIZE (no `+1` in the U8 domain).
                    subs.push(wire::push_local_get(cur, String::new()));
                    subs.push(get.clone());
                    subs.push(push_stack(SIZE));
                    subs.push(push_stack(LT));
                    subs.push(push_stack(AST));
                    // Read the length byte (cur < SIZE just asserted).
                    subs.push(get.clone());
                    subs.push(wire::push_local_get(cur, String::new()));
                    subs.push(push_stack(BYTE));
                    subs.push(push_stack_p1(PUT, flen));
                    // Data fits: len < SIZE - cur (strict; the subtraction
                    // cannot underflow because the walk keeps cur <= SIZE).
                    subs.push(wire::push_local_get(flen, String::new()));
                    subs.push(get.clone());
                    subs.push(push_stack(SIZE));
                    subs.push(wire::push_local_get(cur, String::new()));
                    subs.push(push_stack(SUB));
                    subs.push(push_stack(LT));
                    subs.push(push_stack(AST));
                    // Advance: cur += 1 + len (safe: the fit assert above
                    // proved cur + 1 + len <= SIZE <= 255).
                    subs.push(wire::push_local_get(cur, String::new()));
                    subs.push(wire::push_num(1));
                    subs.push(push_stack(ADD));
                    subs.push(wire::push_local_get(flen, String::new()));
                    subs.push(push_stack(ADD));
                    subs.push(push_stack_p1(PUT, cur));
                }
                // Strict total consumption: cur == SIZE.
                subs.push(get.clone());
                subs.push(push_stack(SIZE));
                subs.push(wire::push_local_get(cur, String::new()));
                subs.push(push_stack(EQ));
                subs.push(push_stack(AST));

                leaves
            }
        };
        if strength != AsDecodeStrength::Full {
            return;
        }
        // Variable-length entry guards consume every intermediate value.
        // Reload their argument slot for each leaf. Fixed entries, casts,
        // exits and container walks keep the checked value on the stack.
        let cut = |subs: &mut Vec<Box<Template<'a>>>, leaf: &FlatLeaf| {
            subs.push(entry.map_or_else(|| push_stack(DUP), |n| n.clone().boxed()));
            subs.push(wire::push_num(leaf.offset as u128));
            subs.push(wire::push_num(leaf.size as u128));
            subs.push(push_stack(CUT));
        };
        // Preserve fault order, including nested fields at flattened offsets.
        for leaf in leaves.iter().filter(|l| l.ty == ValueTy::Address) {
            cut(subs, leaf);
            subs.push(push_stack_p1(CTO, ValueTy::Address as u8));
            subs.push(wire::push_inst(POP));
        }
        for leaf in leaves.iter().filter(|l| l.ty == ValueTy::Bool) {
            cut(subs, leaf);
            subs.push(wire::push_num(0));
            subs.push(push_stack(BYTE));
            subs.push(wire::push_num(1));
            subs.push(push_stack(LE));
            subs.push(push_stack(AST));
        }
    }

    fn container<'a>(
        &mut self,
        src: Box<Template<'a>>,
        l1: &L1Ty,
        keep: bool,
        subs: &mut Vec<Box<Template<'a>>>,
    ) {
        use Bytecode::*;
        let tmp = self.temp();
        subs.push(src);
        if keep {
            // Exit side: the walked value IS the return value — keep one
            // copy on the stack under the walk's temp copy.
            subs.push(push_stack(DUP));
        }
        subs.push(push_stack_p1(PUT, tmp));
        match l1 {
            L1Ty::List(elem) => {
                // The wire Compo could carry a map where a list was
                // declared — assert the shape first.
                subs.push(wire::push_local_get(tmp, String::new()));
                subs.push(push_stack(TLIST));
                subs.push(push_stack(AST));
                self.index_walk(subs, tmp, elem, false);
            }
            L1Ty::Map(k, v) => {
                subs.push(wire::push_local_get(tmp, String::new()));
                subs.push(push_stack(TMAP));
                subs.push(push_stack(AST));
                // keys are declared contract too. The KEYS projection
                // yields the map's CANONICAL KEY BYTES (Value::Bytes — the
                // `extract_key_bytes` normalization), so the key side checks
                // the declared key SHAPE over those bytes (see
                // `key_shape`); the value side checks the
                // declared value TYPE over the original typed values.
                let kl = self.temp();
                subs.push(wire::push_local_get(tmp, String::new()));
                subs.push(push_stack(KEYS));
                subs.push(push_stack_p1(PUT, kl));
                self.index_walk(subs, kl, k, true);
                let vl = self.temp();
                subs.push(wire::push_local_get(tmp, String::new()));
                subs.push(push_stack(VALUES));
                subs.push(push_stack_p1(PUT, vl));
                self.index_walk(subs, vl, v, false);
            }

            _ => unreachable!(),
        }
    }

    fn index_walk(
        &mut self,
        subs: &mut Vec<Box<Template<'_>>>,
        lst: u8,
        elem: &ContainerElemTy,
        keys: bool,
    ) {
        use Bytecode::*;
        let get_lst = || wire::push_local_get(lst, String::new());
        let i = self.temp();
        subs.push(wire::push_num(0));
        subs.push(push_stack_p1(PUT, i));
        let cond = push_double_box(
            LT,
            wire::push_local_get(i, String::new()),
            push_single(LENGTH, get_lst()),
        );
        // The loop body is an IRBLOCK of TWO grouped statements (the block
        // pops each child's trailing value, so every child must be
        // stack-neutral — grouping keeps the guard sequence and the
        // increment each one child).
        let mut guard_stmt: Vec<Box<Template<'_>>> = Vec::new();
        guard_stmt.push(get_lst());
        guard_stmt.push(wire::push_local_get(i, String::new()));
        guard_stmt.push(push_stack(ITEMGET));

        if keys {
            self.key_shape(&mut guard_stmt, elem);
        } else {
            self.element(&mut guard_stmt, elem);
        }
        // i += 1 (after the guard passed; the loop re-asserts the bound).
        let mut step_stmt: Vec<Box<Template<'_>>> = Vec::new();
        step_stmt.push(wire::push_local_get(i, String::new()));
        step_stmt.push(wire::push_num(1));
        step_stmt.push(push_stack(ADD));
        step_stmt.push(push_stack_p1(PUT, i));
        let body: Vec<Box<Template<'_>>> =
            vec![sequence(IRLIST, guard_stmt), sequence(IRLIST, step_stmt)];
        subs.push(push_double_box(
            IRWHILE,
            cond,
            wire::IRNodeArray {
                inst: IRBLOCK,
                subs: body,
            }
            .boxed(),
        ));
    }

    fn key_shape(&mut self, guard_stmt: &mut Vec<Box<Template<'_>>>, key: &ContainerElemTy) {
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
                guard_stmt.push(push_stack(DUP));
                guard_stmt.push(push_stack(SIZE));
                guard_stmt.push(wire::push_num(width));
                guard_stmt.push(push_stack(LE));
                guard_stmt.push(push_stack(AST));
            }
            ContainerElemTy::Scalar(ValueTy::Address) => {
                guard_stmt.push(push_stack(DUP));
                guard_stmt.push(push_stack(SIZE));
                guard_stmt.push(wire::push_num(21));
                guard_stmt.push(push_stack(EQ));
                guard_stmt.push(push_stack(AST));
                guard_stmt.push(push_stack(DUP));
                guard_stmt.push(wire::push_num(0));
                guard_stmt.push(wire::push_num(21));
                guard_stmt.push(push_stack(CUT));
                guard_stmt.push(push_stack_p1(CTO, ValueTy::Address as u8));
                guard_stmt.push(wire::push_inst(POP));
            }
            ContainerElemTy::Scalar(ValueTy::Bytes) => {
                guard_stmt.push(push_stack(DUP));
                guard_stmt.push(push_stack(SIZE));
                guard_stmt.push(wire::push_num(0));
                guard_stmt.push(push_stack(GT));
                guard_stmt.push(push_stack(AST));
            }

            ContainerElemTy::Struct(_) => return self.element(guard_stmt, key),
            ContainerElemTy::Scalar(_) => {
                // Bool/Nil keys are grammar-rejected — nothing to
                // check; the arm exists for exhaustiveness only.
            }
        }
        // The guard consumed its own DUP copies; the walked key stays on
        // the stack — drop it (walk-only).
        guard_stmt.push(wire::push_inst(POP));
    }

    fn element(&mut self, subs: &mut Vec<Box<Template<'_>>>, elem: &ContainerElemTy) {
        use Bytecode::*;
        match elem {
            ContainerElemTy::Scalar(vt) => {
                subs.push(push_stack_p1(TIS, *vt as u8));
                subs.push(push_stack(AST));
            }
            ContainerElemTy::Struct(schema) => {
                assert_bytes(subs);
                self.value_steps(schema, subs, AsDecodeStrength::Full, None);
                subs.push(wire::push_inst(POP));
            }
        }
    }
}

fn assert_bytes(subs: &mut Vec<Box<Template<'_>>>) {
    use Bytecode::*;
    subs.push(push_stack(DUP));
    subs.push(push_stack_p1(TIS, ValueTy::Bytes as u8));
    subs.push(push_stack(AST));
}

/// Stack operations take their inputs from preceding items. Operations
/// whose tree form requires children use raw bytes here instead.
pub(crate) fn push_stack<X>(inst: Bytecode) -> Box<IR<X>> {
    if inst.ir_form() == vmwire::rt::bytecode::IrForm::RawOnly {
        return wire::push_inst(inst);
    }
    IRNodeBytecodes {
        codes: vec![inst as u8],
    }
    .boxed()
}

pub(crate) fn push_stack_p1<X>(inst: Bytecode, para: u8) -> Box<IR<X>> {
    if inst.ir_form() == vmwire::rt::bytecode::IrForm::RawOnly {
        return IR::boxed_from(IRNodeParam1 {
            inst,
            para,
            text: String::new(),
        });
    }
    IRNodeBytecodes {
        codes: vec![inst as u8, para],
    }
    .boxed()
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
