use super::*;

/// Match only a complete, single stack instruction from typed lowering.
/// Extra bytes, including additional valid instructions, prevent the fold.
pub(super) fn stack_op(node: &FitIR) -> Option<Bytecode> {
    if let Some(leaf) = node.as_leaf() {
        return (leaf.inst.ir_form() == vmwire::rt::bytecode::IrForm::RawOnly).then_some(leaf.inst);
    }
    let [code] = *node.as_bytecodes()?.codes.as_slice() else {
        return None;
    };
    Bytecode::try_from_u8(code)
        .ok()
        .filter(|op| op.metadata().param == 0)
}

fn stack_param(node: &FitIR, op: Bytecode) -> Option<u8> {
    if let Some(p) = node.as_param1() {
        return (p.inst == op && op.ir_form() == vmwire::rt::bytecode::IrForm::RawOnly)
            .then_some(p.para);
    }
    let [code, value] = *node.as_bytecodes()?.codes.as_slice() else {
        return None;
    };
    (code == op as u8).then_some(value)
}

fn stack_run(subs: &[Box<FitIR>], start: usize, ops: &[Bytecode]) -> bool {
    subs.get(start..)
        .and_then(|tail| tail.get(..ops.len()))
        .is_some_and(|run| {
            run.iter()
                .zip(ops)
                .all(|(node, &op)| stack_op(node) == Some(op))
        })
}

/// the list side of a `FramePlan` — `kind` is index-aligned with
/// slots; `lits` carries the compile-time element values of `Rodata`
/// tables (empty for the other kinds; T19: one full u128 per element, the
/// low `stride` bytes are materialized little-endian at emit time); `ew`
/// is each slot's fixed ELEMENT WIDTH in bits (8/16/32/64/128; 0 = unset —
/// A list stores one element type, fixed by its creation
/// literals or its first appended / item-set value, and every later store
/// must match).
#[derive(Debug, Clone, Default)]
pub(crate) struct ListPlanData {
    pub(crate) kind: Vec<ListKind>,
    pub(crate) lits: Vec<Vec<u128>>,
    pub(crate) ew: Vec<u32>,
    /// slot is a map-produced Bytes-element list (KEYS / a Bytes-
    /// valued VALUES). Index-aligned with slots; false elsewhere.
    #[allow(dead_code)]
    pub(crate) bytes_elem: Vec<bool>,
}

/// Traverse one representation per node. The backend still uses the
/// expanded sequence for layout and guard operations. Including the FitIR
/// inputs as well would count their reads and writes twice.
pub(crate) fn children(node: &FitIR) -> Vec<&FitIR> {
    match node.expanded() {
        Some(inner) => vec![inner],
        None => node.inputs(),
    }
}

/// Inspect the concrete operation. A conversion can keep a checked value
/// even when its last instruction is an assertion, so the caller must use
/// the original node's return_value() for the result contract.
pub(crate) fn shape_view(node: &FitIR) -> &FitIR {
    if let Some(inner) = node.expanded() {
        return shape_view(inner);
    }
    node
}

/// The planner admits PUTX only when its index is known. Include raw PUT
/// tails inside recognized assignments, which have no tree-form operand.
pub(crate) fn expression_store(node: &FitIR, policy: &chain_policy::ChainPolicy) -> Option<usize> {
    use Bytecode::*;
    match Bytecode::try_from_u8(node.bytecode()).ok()? {
        PUT => node.as_param1_single().map(|n| n.para as usize),
        PUTX => node
            .as_double()
            .and_then(|n| local_x_slot_index(&n.subx, "PUTX", policy).ok())
            .map(usize::from),
        XOP => compact_local_update(node).map(|(_, slot, _)| slot as usize),
        IRLIST => local_compound_assign_parts(node)
            .map(|(_, slot, _)| slot as usize)
            .or_else(|| value_field_write_stmt_parts(node).map(|(_, _, _, slot)| slot as usize))
            .or_else(|| {
                value_field_compound_stmt_parts(node).map(|(_, _, _, slot, _, _)| slot as usize)
            }),
        _ => None,
    }
}

/// Preserve the HVM GET before a later operand can overwrite its slot.
/// Inspect expanded operations and both branches, including temporary slots.
pub(crate) fn expression_writes(
    node: &FitIR,
    slot: usize,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    let node = shape_view(node);
    expression_store(node, policy) == Some(slot)
        || node
            .inputs()
            .into_iter()
            .any(|n| expression_writes(n, slot, policy))
}

/// Pre-pass result: slot types + whether each slot must be zero-initialized
/// (a slot whose first touch is a read, or whose first write sits under a
/// conditional, must be zeroed; `var x = 0` prologues disappear otherwise)
/// + the list storage plan.
pub(crate) struct FramePlan {
    pub(crate) slot: Vec<SlotTy>,
    pub(crate) needs_zero: Vec<bool>,
    pub(crate) list: ListPlanData,
    /// remove/insert pair marks (Root on the REMOVE statement,
    /// Skip on the INSERT sibling) — produced by the same plan() sequence
    /// walk, consumed by the lowering's statement dispatch.
    pub(crate) pair: PairPlan,
    /// Task-1 width model: per-slot joined uint widths (None = a bool-ish
    /// value can flow in; consumers keep the legacy uniform-u64 behavior).
    pub(crate) slot_w: Vec<Option<u32>>,
    /// narrow-PUT face: slots whose `as bytes` view must follow the LAST
    /// assignment's width (the write sites carry mixed static widths) — the
    /// lowering keeps a 1-byte runtime width shadow in the frame for each
    /// of them (semantics ground truth in the DynW doc on
    /// [`join_slot_widths`]).
    pub(crate) dyn_w: Vec<bool>,
    /// Task 7: the admitted single constant HGROW's segment count (the
    /// frame reserves and zero-fills `seg × Heap::SEGLEN` bytes for the
    /// heap block, plus the grown-flag word). None = no heap_grow in the
    /// body (heap reads/writes then face a length-0 heap: everything but
    /// the empty read traps HeapError(44) at runtime, exactly like the
    /// interpreter before its first grow).
    pub(crate) heap: Option<u8>,
}

/* ------------------------------------------------------------------ */
/* compo-list shape analysis (plan() = single source of  */
/* truth for admit/reject/lower-data; doc 74 E3/E6, doc 73 E7/E8).     */
/* ------------------------------------------------------------------ */

/// The source shape of a list-creating `PUT`: `[]`/`new_list()` (a bare
/// NEWLIST leaf) or `[e0..eN-1]` (the `[elements…, count, PACKLIST]` IRLISTR
/// wrapper built by `context.rs build_list_node`). Returns the element
/// array + count for the PACKLIST form.
pub(crate) enum ListCreate<'a> {
    NewList,
    PackList { arr: &'a IRNodeArray, n: u64 },
}

pub(crate) fn list_create_src<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<ListCreate<'a>> {
    // A reference struct expands to the same PACKLIST form as a list
    // literal. Both use the same storage plan for a PUT binding.
    if let Some(inner) = node.expanded() {
        return list_create_src(inner, policy);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    match op {
        Bytecode::NEWLIST => {
            node.as_leaf()?;
            Some(ListCreate::NewList)
        }
        Bytecode::IRLISTR => {
            let arr = node.as_array()?;
            // [..., count_literal, PACKLIST]: the wrapper must have ≥2 subs,
            // the last is the PACKLIST marker leaf, the second-to-last the
            // element count literal, and the count must equal the number of
            // element subs in front of it.
            if arr.subs.len() < 2 {
                return None;
            }
            let last = &*arr.subs[arr.subs.len() - 1];
            let pack = last.as_leaf()?;
            if pack.inst != Bytecode::PACKLIST {
                return None;
            }
            let cnt = &*arr.subs[arr.subs.len() - 2];
            let v = crate::lang::ir_literal_value(cnt, policy).ok().flatten()?;
            let n = v.extract_u128().ok()?;
            if n != (arr.subs.len() - 2) as u128 {
                return None;
            }
            if n > u64::MAX as u128 {
                return None;
            }
            Some(ListCreate::PackList { arr, n: n as u64 })
        }
        _ => None,
    }
}

/// the value-form struct assembly pair inside a statement
/// array — `[e0..eN-1, count, PACKLIST, ITEMCAT]` (the construction
/// lowering, expr.rs parse_struct_construction / build_ref_freeze). The
/// rv64 backend folds the pair into one native bytes build (audit §5.3b):
/// the fresh PACKLIST result is a stack value the slot model cannot
/// represent, and the ITEMCAT arm needs a list-slot receiver — neither
/// exists on this chain. Returns (pack_pos, n) — the PACKLIST marker's
/// sub index and the element count.
///
/// Shape law: the element run ALWAYS starts at the array head (both
/// producers build `subs = fields…, count, PACKLIST, ITEMCAT`), so the
/// count literal ties the fold to the whole array prefix through a
/// conservative STACK-EFFECT simulation (see [`assembly_stack_effect`]):
/// the region's net push count must equal the literal. A post-assembly
/// tail (the C1/D3-a `DUP; SIZE; PU8 255; LE; AST` total assert, always
/// inserted on
/// the merged branch) breaks nothing: the fold consumes only
/// `[0..=pack_pos+1)`, the assert subs walk and emit normally on the
/// folded value. An unmodeled prefix (a shape the simulator refuses)
/// fails the tie and the array falls through to the canonical
/// per-opcode rejects — never mis-consumed.
pub(crate) fn packcat_fold_parts(
    subs: &[Box<FitIR>],
    policy: &chain_policy::ChainPolicy,
) -> Option<(usize, u64)> {
    // the pair (count, PACKLIST, ITEMCAT) needs 3 subs behind the
    // smallest one-element run
    if subs.len() < 4 {
        return None;
    }
    for j in 1..subs.len().saturating_sub(1) {
        // VmIR encodes a non-tail PACKLIST as a single raw opcode.
        if !matches!(&*subs[j], FitIR::PACKLIST(_))
            && stack_op(&subs[j]) != Some(Bytecode::PACKLIST)
        {
            continue;
        }
        if stack_op(&subs[j + 1]) != Some(Bytecode::ITEMCAT) {
            continue;
        }
        let cnt = &*subs[j - 1];
        let v = crate::lang::ir_literal_value(cnt, policy).ok().flatten()?;
        let Some(n) = v.extract_u128().ok() else {
            return None;
        };
        if n == 0 || n > u64::MAX as u128 {
            return None;
        }
        // the region's net stack effect must equal the pack's element
        // count (the count literal counts STACK VALUES, not subs — a
        // varlen field's D-S18 frame segment nets zero over its value)
        let mut eff = 0i64;
        for e in &subs[..j - 1] {
            eff += assembly_stack_effect(&**e, policy)?;
        }
        if eff != n as i64 {
            return None;
        }
        return Some((j, n as u64));
    }
    None
}

/// The conservative net stack effect of one assembly-region sub (values
/// pushed minus consumed), RECURSIVE — a cast single wraps a whole value
/// expression whose own pushes count. `None` = unmodeled — the fold
/// refuses (the array then hits the canonical per-opcode rejects). Only
/// the shapes the producers emit are modeled; everything else
/// stays outside the fold's reach (fail-safe, no wrong-consumption).
fn assembly_stack_effect(node: &FitIR, policy: &chain_policy::ChainPolicy) -> Option<i64> {
    use Bytecode::*;
    let node = fuse_unwrap(node);
    if let Some(op) = stack_op(node) {
        use vmwire::rt::bytecode::StackEffect;
        return match op.stack_effect() {
            StackEffect::Fixed { input, output } => Some(i64::from(output) - i64::from(input)),
            _ => None,
        };
    }
    // A fold-shaped construction array nets +1 (the folded
    // bytes value) — a NESTED construction as another fold's field
    // value (Wrap { p: Point { .. }, .. }); the inner fold evaluates
    // through the same emit path and yields exactly one descriptor
    if let Some(arr) = node.as_array()
        && arr.inst == Bytecode::IRLISTR
        && packcat_fold_parts(&arr.subs, policy).is_some()
    {
        return Some(1);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    // one-sub shapes first (the cast family preserves height; PUT binds
    // its value away)
    if let Some(sg) = node.as_single() {
        let inner = assembly_stack_effect(&*sg.subx, policy)?;
        return match op {
            CU8 | CU16 | CU32 | CU64 | CU128 | CBYTES | CTO | SIZE | ITEMCAT => Some(inner),
            _ => None,
        };
    }
    if let Some(p1) = node.as_param1_single() {
        let inner = assembly_stack_effect(&*p1.subx, policy)?;
        return match op {
            PUT => Some(inner - 1),
            _ => None,
        };
    }
    if matches!(node, FitIR::PU8(_) | FitIR::PU16(_) | FitIR::GET(_)) {
        return Some(1);
    }
    if node.as_params().is_some() {
        return match op {
            PBUF | PBUFL | PNBUF => Some(1),
            _ => None,
        };
    }
    // two-sub shapes: two in, one out
    if let Some(db) = node.as_double() {
        let x = assembly_stack_effect(&*db.subx, policy)?;
        let y = assembly_stack_effect(&*db.suby, policy)?;
        return match op {
            CAT | BYTE | ADD | SUB | MUL | DIV | EQ | NEQ | LT | LE | GT | GE | AND | OR
            | ITEMGET => Some(x + y - 1),
            _ => None,
        };
    }
    // three-sub shapes: three in, one out
    if let Some(tr) = node.as_triple() {
        let x = assembly_stack_effect(&*tr.subx, policy)?;
        let y = assembly_stack_effect(&*tr.suby, policy)?;
        let z = assembly_stack_effect(&*tr.subz, policy)?;
        return match op {
            CUT | BUFSET => Some(x + y + z - 2),
            _ => None,
        };
    }
    if node.as_leaf().is_some() {
        return match op {
            P0 | P1 | P2 | P3 | PTRUE | PFALSE | GET0 | GET1 | GET2 | GET3 => Some(1),
            POP => Some(-1),
            _ => None,
        };
    }
    None
}

/// One region sub of a foldable assembly: a value expression (evaluated
/// as-is) or a D-S18 frame segment (the varlen field's `len8 ++ data`
/// framing, consumed natively by the fold's emission).
pub(crate) enum RegionOp {
    Value(usize),
    FrameSeg(usize),
}

/// Both entry and cast guards check a fixed width followed by address
/// fields, then canonical boolean bytes. The caller checks the input and
/// whether the final value must be discarded.
fn fixed_guard(
    subs: &[Box<FitIR>],
    policy: &chain_policy::ChainPolicy,
) -> Option<(u64, Vec<u64>, Vec<u64>, usize)> {
    use Bytecode::*;
    let literal = |i: usize| {
        let value = crate::lang::ir_literal_value(subs.get(i)?, policy).ok()??;
        u64::try_from(value.extract_u128().ok()?).ok()
    };
    if !stack_run(subs, 1, &[DUP, SIZE]) || !stack_run(subs, 4, &[EQ, AST]) {
        return None;
    }
    let size = literal(3)?;
    let mut j = 6;
    let mut addresses = Vec::new();
    while stack_run(subs, j, &[DUP]) && literal(j + 2)? != 1 {
        if literal(j + 2)? != field::Address::SIZE as u64
            || !stack_run(subs, j + 3, &[CUT])
            || stack_param(subs.get(j + 4)?, CTO)? != crate::ValueTy::Address as u8
            || subs.get(j + 5)?.as_leaf()?.inst != POP
        {
            return None;
        }
        addresses.push(literal(j + 1)?);
        j += 6;
    }
    let mut bools = Vec::new();
    while stack_run(subs, j, &[DUP]) {
        if literal(j + 2)? != 1
            || !stack_run(subs, j + 3, &[CUT])
            || literal(j + 4)? != 0
            || !stack_run(subs, j + 5, &[BYTE])
            || literal(j + 6)? != 1
            || !stack_run(subs, j + 7, &[LE, AST])
        {
            return None;
        }
        bools.push(literal(j + 1)?);
        j += 9;
    }
    Some((size, addresses, bools, j))
}

pub(crate) fn decode_guard_block_parts<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<(&'a FitIR, u64, Vec<u64>, Vec<u64>)> {
    let arr = node.as_array()?;
    let (size, addresses, bools, end) = fixed_guard(arr, policy)?;
    (end == arr.len()).then(|| (&*arr[0], size, addresses, bools))
}

pub(crate) fn entry_guard_run_parts(
    subs: &[Box<FitIR>],
    i: usize,
    policy: &chain_policy::ChainPolicy,
) -> Option<(u64, Vec<u64>, Vec<u64>, usize)> {
    use Bytecode::*;
    let run = subs.get(i..)?;
    let input = fuse_unwrap(run.first()?);
    if !matches!(input.opcode(), Some(GET0 | GET1 | GET2 | GET3 | GET)) {
        return None;
    }
    let (size, addresses, bools, end) = fixed_guard(run, policy)?;
    if !(1..=65535).contains(&size) || run.get(end)?.as_leaf()?.inst != POP {
        return None;
    }
    Some((size, addresses, bools, end + 1))
}

/// Dynamic total-size assertion after the folded ITEMCAT.
pub(crate) fn assembly_assert_tail(
    subs: &[Box<FitIR>],
    i: usize,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    use Bytecode::*;
    stack_run(subs, i, &[DUP, SIZE])
        && stack_run(subs, i + 3, &[LE, AST])
        && crate::lang::ir_literal_value(&subs[i + 2], policy)
            .ok()
            .flatten()
            .and_then(|v| v.extract_u128().ok())
            == Some(255)
}

/// One variable-length field framed by its one-byte length.
pub(crate) fn ds18_frame_segment(subs: &[Box<FitIR>], i: usize) -> bool {
    use Bytecode::*;
    stack_run(subs, i, &[DUP, SIZE, CU8, SWAP, CAT])
}

/// The foldable operation list over the region `subs[..region_end]`:
/// value expressions and D-S18 segments, nothing else (a bare stack leaf
/// outside a segment — the ref-freeze varlen chain's ITEMGET/PUT leaves —
/// refuses the fold; the array keeps the canonical per-opcode reject).
pub(crate) fn assembly_region_ops(
    subs: &[Box<FitIR>],
    region_end: usize,
    policy: &chain_policy::ChainPolicy,
) -> Option<Vec<RegionOp>> {
    let mut ops = Vec::new();
    let mut i = 0usize;
    while i < region_end {
        if ds18_frame_segment(subs, i) {
            ops.push(RegionOp::FrameSeg(i));
            i += 5;
            continue;
        }
        // No standalone stack operation is a field value.
        let view = fuse_unwrap(&subs[i]);
        if view.as_bytecodes().is_some()
            || stack_op(view).is_some()
            || view.opcode() == Some(Bytecode::POP)
        {
            return None;
        }
        // the value's own net effect must be exactly +1 (a field value)
        if assembly_stack_effect(&*subs[i], policy) != Some(1) {
            return None;
        }
        ops.push(RegionOp::Value(i));
        i += 1;
    }
    Some(ops)
}

/// the source shape of a map-creating `PUT`: `new_map()` (a bare
/// NEWMAP leaf) or `map{k0: v0, ..}` (the `[k0,v0,.., count, PACKMAP]`
/// IRLISTR wrapper built by `expr.rs parse_map_literal`; `count` is the
/// TOTAL item count = 2 × pairs). Returns the item array + count.
pub(crate) enum MapCreate<'a> {
    NewMap,
    PackMap { arr: &'a IRNodeArray, n: u64 },
}

pub(crate) fn map_create_src<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<MapCreate<'a>> {
    // same wrapper transparency as list_create_src.
    if let Some(inner) = node.expanded() {
        return map_create_src(inner, policy);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    match op {
        Bytecode::NEWMAP => {
            node.as_leaf()?;
            Some(MapCreate::NewMap)
        }
        Bytecode::IRLISTR => {
            let arr = node.as_array()?;
            if arr.subs.len() < 2 {
                return None;
            }
            let last = &*arr.subs[arr.subs.len() - 1];
            let pack = last.as_leaf()?;
            if pack.inst != Bytecode::PACKMAP {
                return None;
            }
            let cnt = &*arr.subs[arr.subs.len() - 2];
            let v = crate::lang::ir_literal_value(cnt, policy).ok().flatten()?;
            let n = v.extract_u128().ok()?;
            if n != (arr.subs.len() - 2) as u128 {
                return None;
            }
            if n % 2 != 0 || n > u64::MAX as u128 {
                return None;
            }
            Some(MapCreate::PackMap { arr, n: n as u64 })
        }
        _ => None,
    }
}

/// is `t` a list storage class (uint-element or Bytes-element)?
pub(crate) fn is_list_slot(t: SlotTy) -> bool {
    matches!(t, SlotTy::List | SlotTy::ListBytes)
}

/// is `t` a map descriptor slot?
pub(crate) fn is_map_slot(t: SlotTy) -> bool {
    matches!(t, SlotTy::Map(_))
}

/// the map value species a slot currently carries (Unset = no write
/// reached it yet).
pub(crate) fn map_slot_kind(slot: &[SlotTy], idx: usize) -> MapValKind {
    match slot.get(idx) {
        Some(SlotTy::Map(k)) => *k,
        _ => MapValKind::Unset,
    }
}

/// FitIR retains the indexed assignment, so neither planner nor emitter
/// needs to reconstruct the receiver from generated code. A directly built
/// low-level IRLIST still has to match the exact stack sequence and final POP.
pub(crate) fn compound_assign_parts(node: &FitIR) -> Option<(&FitIR, &FitIR, &FitIR, Bytecode)> {
    if let Some(c) = node.as_item_update() {
        return Some((&c.value, &c.receiver, &c.index, c.op.bytecode()));
    }
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 5 {
        return None;
    }
    // subs[3] must be the exact compiler-generated item fragment
    let raw = arr.subs[3].as_bytecodes()?;
    let op = crate::lang::compound::item_compound_op(&raw.codes)?;
    // subs[4] must be the no-retval POP terminator discarding the container
    let tail = arr.subs[4].as_leaf()?;
    if tail.inst != Bytecode::POP {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], op))
}

/// Read the same compact update from semantic FitIR and lifted VmIR.
/// Keep this path separate from the wide fragment. In particular XOP on a
/// list evaluates its integer RHS before the runtime fault, whereas a wide
/// fragment on a list has always been rejected by the RV64 frontend.
pub(crate) fn compact_local_update(node: &FitIR) -> Option<(&FitIR, u8, LxOp)> {
    if let Some(c) = node.as_local_update() {
        return c.compact_local();
    }
    let p = node.as_param1_single()?;
    if p.inst != Bytecode::XOP {
        return None;
    }
    let (op, slot) = decode_local_operand_mark(p.para);
    Some((&p.subx, slot, op))
}

/// High slots do not fit in XOP. Their explicit assignment and lifted
/// GET/SWAP/op/PUT sequence share the same right-hand-side-first semantics.
pub(crate) fn local_compound_assign_parts(node: &FitIR) -> Option<(&FitIR, u8, Bytecode)> {
    if let Some(c) = node.as_local_update() {
        if c.slot < crate::lang::compound::LOCAL_COMPOUND_XOP_LIMIT {
            return None;
        }
        return Some((&c.value, c.slot, c.op.bytecode()));
    }
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 2 {
        return None;
    }
    let raw = arr.subs[1].as_bytecodes()?;
    let (idx, op) = crate::lang::compound::local_compound_parts(&raw.codes)?;
    Some((&*arr.subs[0], idx, op))
}

/// the struct field WRITE statement `q.x = v` — the §8.10
/// reference-form lowering is a statement ARRAY with leaf subs
/// (`recv; idx; *v*; ITEMSET; POP`, lang/syntax/expr.rs), unlike the plain
/// container write's `IRNodeTriple`. The rv64 backend consumes it natively
/// with exactly the ITEMSET statement semantics (one evaluation of each
/// subtree, receiver must be a plain GET of a list slot — the ref struct's
/// arena base). Returns (receiver, index, value) when `node` is exactly
/// that shape; every other IRLIST payload keeps the generic statement walk.
pub(crate) fn field_write_stmt_parts(node: &FitIR) -> Option<(&FitIR, &FitIR, &FitIR)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 5 {
        return None;
    }
    if stack_op(&arr.subs[3]) != Some(Bytecode::ITEMSET) {
        return None;
    }
    let tail = arr.subs[4].as_leaf()?;
    if tail.inst != Bytecode::POP {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2]))
}

/// the struct field COMPOUND assignment `q.x op= v` — the §8.10
/// D-S16 lowering is a 9-sub statement array of individual leaves
/// (`*v*; recv; idx; DUPN 2; ITEMGET; ROLL 3; op; ITEMSET; POP`,
/// lang/syntax/expr.rs). Both this form and indexed assignment lower to
/// the same native read-modify-write sequence with a right-hand side first.
pub(crate) fn field_compound_stmt_parts(
    node: &FitIR,
) -> Option<(&FitIR, &FitIR, &FitIR, Bytecode)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 9 {
        return None;
    }
    // subs[3]/subs[5]: the DUPN 2 / ROLL 3 shuffle leaves
    if stack_param(&arr.subs[3], Bytecode::DUPN)? != 2 {
        return None;
    }
    if stack_op(&arr.subs[4]) != Some(Bytecode::ITEMGET) {
        return None;
    }
    if stack_param(&arr.subs[5], Bytecode::ROLL)? != 3 {
        return None;
    }
    // subs[6]: the arithmetic leaf (ADD/SUB/MUL/DIV)
    let aop = stack_op(&arr.subs[6]).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    if stack_op(&arr.subs[7]) != Some(Bytecode::ITEMSET) {
        return None;
    }
    let tail = arr.subs[8].as_leaf()?;
    if tail.inst != Bytecode::POP {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], aop))
}

/// the value-form field write `p.x = v` — the statement
/// array `[GET p; PU8 off; v; BUFSET; PUT p]` (expr.rs assign_field's
/// fixed-leaf patch; the receiver slot holds the struct's bytes wire per
/// D11-a). Returns (receiver, ost, src, put_slot). The value-form analogue
/// of [`field_write_stmt_parts`] (whose ITEMSET+POP tail serves the
/// ref-form list slot); here the BUFSET leaf patches the bytes slot and
/// the PUT tail stores the patched buffer back.
pub(crate) fn value_field_write_stmt_parts(node: &FitIR) -> Option<(&FitIR, &FitIR, &FitIR, u8)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 5 {
        return None;
    }
    if stack_op(&arr.subs[3]) != Some(Bytecode::BUFSET) {
        return None;
    }
    let put = stack_param(&arr.subs[4], Bytecode::PUT)?;
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], put))
}

fn field_read_width(read: &[Box<FitIR>]) -> Option<u32> {
    use Bytecode::*;
    match read {
        [byte] if stack_op(byte) == Some(BYTE) => Some(1),
        [len, cut] | [len, cut, _] if stack_op(cut) == Some(CUT) => {
            let width = u32::try_from(plain_int_literal(len)?).ok()?;
            let cast = match width {
                1 => CU8,
                2 => CU16,
                4 => CU32,
                8 => CU64,
                16 => CU128,
                _ => return None,
            };
            (read.len() == 2 || stack_op(&read[2]) == Some(cast)).then_some(width)
        }
        _ => None,
    }
}

/// the value-form field compound `p.x op= v` — the D-S16 chain
/// `[v; GET p; PU8 off; DUPN 2; read…; ROLL 3; op; BUFSET; PUT p]` (expr.rs
/// assign_field's compound arm). The read form is width-shaped:
/// `{BYTE}` (u8) | `{PU8 len; CUT}` (bool) | `{PU8 len; CUT; cast}` (other
/// uints) — 9/10/11 subs. Returns (value, receiver, ost, put_slot, aop, width).
pub(crate) fn value_field_compound_stmt_parts(
    node: &FitIR,
) -> Option<(&FitIR, &FitIR, &FitIR, u8, Bytecode, u32)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || !(9..=11).contains(&arr.subs.len()) {
        return None;
    }
    let n = arr.subs.len();
    // shuffle leaves: DUPN 2 after the offset literal, ROLL 3 before the op
    if stack_param(&arr.subs[3], Bytecode::DUPN)? != 2 {
        return None;
    }
    if stack_param(&arr.subs[n - 4], Bytecode::ROLL)? != 3 {
        return None;
    }
    // read form: {BYTE} | {PU8 len, CUT} | {PU8 len, CUT, cast}
    let width = field_read_width(&arr.subs[4..n - 4])?;
    let aop = stack_op(&arr.subs[n - 3]).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    if stack_op(&arr.subs[n - 2]) != Some(Bytecode::BUFSET) {
        return None;
    }
    let put = stack_param(&arr.subs[n - 1], Bytecode::PUT)?;
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], put, aop, width))
}

/// the value-container field patch `coll[i].x = v` — the
/// D-S10 statement array (expr.rs assign_field's ItemGet base, fixed
/// leaf): `[coll; idx; DUPN 2; ITEMGET; PU8 off; v; BUFSET; ITEMSET; POP]`
/// (9 subs). The DUPN/ITEMGET leaves are the stack machinery keeping
/// coll+idx single-evaluated; the fold stores the patched field bytes in
/// place (item_get yields fresh copies — no row alias). Returns
/// (coll, idx, value, off).
pub(crate) fn item_field_patch_stmt_parts<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<(&'a FitIR, &'a FitIR, &'a FitIR, u64)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || arr.subs.len() != 9 {
        return None;
    }
    if stack_param(&arr.subs[2], Bytecode::DUPN)? != 2 {
        return None;
    }
    if stack_op(&arr.subs[3]) != Some(Bytecode::ITEMGET) {
        return None;
    }
    let off = crate::lang::ir_literal_value(&*arr.subs[4], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok())
        .and_then(|v| u64::try_from(v).ok())?;
    if stack_op(&arr.subs[6]) != Some(Bytecode::BUFSET) {
        return None;
    }
    if stack_op(&arr.subs[7]) != Some(Bytecode::ITEMSET) {
        return None;
    }
    let tail = arr.subs[8].as_leaf()?;
    if tail.inst != Bytecode::POP {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[5], off))
}

/// the value-container field compound `coll[i].x op= v` — the
/// D-S16 chain (expr.rs assign_field's ItemGet base compound):
/// `[v; coll; idx; DUPN 2; ITEMGET; PU8 off; DUPN 2; read…; ROLL 5; op;
/// BUFSET; ITEMSET; POP]` — the read form is width-shaped (`{BYTE}` u8 |
/// `{PU8 len; CUT}` bool | `{PU8 len; CUT; cast}` uints) — 13/14/15 subs.
/// Returns (value, coll, idx, off, aop, width).
pub(crate) fn item_field_compound_stmt_parts<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<(&'a FitIR, &'a FitIR, &'a FitIR, u64, Bytecode, u32)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || !(13..=15).contains(&arr.subs.len()) {
        return None;
    }
    let n = arr.subs.len();
    if stack_param(&arr.subs[3], Bytecode::DUPN)? != 2 {
        return None;
    }
    if stack_op(&arr.subs[4]) != Some(Bytecode::ITEMGET) {
        return None;
    }
    let off = crate::lang::ir_literal_value(&*arr.subs[5], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok())
        .and_then(|v| u64::try_from(v).ok())?;
    if stack_param(&arr.subs[6], Bytecode::DUPN)? != 2 {
        return None;
    }
    // read form at 7..
    let width = field_read_width(&arr.subs[7..n - 5])?;
    if stack_param(&arr.subs[n - 5], Bytecode::ROLL)? != 5 {
        return None;
    }
    let aop = stack_op(&arr.subs[n - 4]).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    if stack_op(&arr.subs[n - 3]) != Some(Bytecode::BUFSET) {
        return None;
    }
    if stack_op(&arr.subs[n - 2]) != Some(Bytecode::ITEMSET) {
        return None;
    }
    let tail = arr.subs[n - 1].as_leaf()?;
    if tail.inst != Bytecode::POP {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], off, aop, width))
}

/// Does this expression's VALUE classify as a list under the shape set?
/// Used by plan()'s escape check (a list value flowing into any consumer
/// outside the five admitted ops is a reject naming that consumer's
/// opcode) and by the PUT arm's alias detection.
pub(crate) fn expr_is_list_valued(
    node: &FitIR,
    slot: &[SlotTy],
    policy: &chain_policy::ChainPolicy,
) -> bool {
    // the honest retval lives on the ORIGINAL node — a decode-guard
    // wrapper returns a value over a statement-shaped inner block, so the
    // IRBLOCK/IRLIST arm below must consult the wrapper's own declaration.
    let hr = node.return_value();
    if let Some(inner) = node.expanded() {
        return expr_is_list_valued_inner(inner, slot, hr, policy);
    }
    expr_is_list_valued_inner(node, slot, hr, policy)
}

/// The wrapper-free body of `expr_is_list_valued` (`hr` = the ORIGINAL
/// node's retval declaration, which can differ from its inner operand).
fn expr_is_list_valued_inner(
    node: &FitIR,
    slot: &[SlotTy],
    hr: bool,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    let Ok(op) = Bytecode::try_from_u8(node.bytecode()) else {
        return false;
    };
    use Bytecode::*;
    match op {
        NEWLIST | PACKLIST | APPEND | CLEAR => true,
        // ITEMSET yields the receiver itself (bytecode metadata
        // return_value=1) — at a block drop position it is the admitted
        // mutation statement form; in a value position the escape check
        // rejects the consumer, exactly like APPEND.
        ITEMSET => true,
        // remove/insert yield the receiver (bytecode metadata
        // return_value=1) — a pair-marked node at a block drop position is
        // the admitted mutation form (the escape-check gate consults the
        // pair marks); unmarked nodes were already plan-rejected.
        REMOVE | INSERT => true,
        // MERGE yields the receiver itself (the source's elements are
        // appended into it); KEYS/VALUES yield a fresh list (and fault 83
        // on a list receiver). All three are list-valued in a value
        // position.
        MERGE | KEYS | VALUES => true,
        // CLONE yields a fresh container of the receiver's species —
        // list-valued on every admitted (list) receiver. The opt-in PUT
        // binding is its only admitted consumer; everything else keeps
        // the escape reject.
        CLONE => true,
        // the compound item assignment's IRList shape is a
        // statement (its POP tail discards the container) — at a block drop
        // position it is the admitted mutation form, like APPEND/ITEMSET.
        IRLIST | IRLISTR | IRBLOCK | IRBLOCKR if compound_assign_parts(node).is_some() => true,
        GET | GET0 | GET1 | GET2 | GET3 => slot_get_index(node, policy)
            .map(|i| {
                matches!(
                    slot.get(i as usize),
                    Some(SlotTy::List) | Some(SlotTy::ListBytes)
                )
            })
            .unwrap_or(false),
        CHOOSE | IRIFR => node
            .as_triple()
            .map(|t| {
                expr_is_list_valued(&*t.suby, slot, policy)
                    || expr_is_list_valued(&*t.subz, slot, policy)
            })
            .unwrap_or(false),
        IRLIST | IRLISTR | IRBLOCK | IRBLOCKR => node
            .as_array()
            .filter(|_| hr)
            .and_then(|a| a.subs.last())
            .map(|s| expr_is_list_valued(&**s, slot, policy))
            .unwrap_or(false),
        _ => false,
    }
}

/// does this expression's VALUE classify as a MAP under the shape
/// set? The map analogue of `expr_is_list_valued` — a map value flowing
/// into any consumer outside the admitted map ops is a reject naming that
/// consumer's opcode (PUT binding of a plain alias/create is intercepted
/// by the PUT arm before this check).
pub(crate) fn expr_is_map_valued(
    node: &FitIR,
    slot: &[SlotTy],
    policy: &chain_policy::ChainPolicy,
) -> bool {
    let hr = node.return_value(); // the wrapper's honest declaration
    if let Some(inner) = node.expanded() {
        return expr_is_map_valued_inner(inner, slot, hr, policy);
    }
    expr_is_map_valued_inner(node, slot, hr, policy)
}

/// The wrapper-free body of `expr_is_map_valued` (see
/// `expr_is_list_valued_inner` for the `hr` convention).
fn expr_is_map_valued_inner(
    node: &FitIR,
    slot: &[SlotTy],
    hr: bool,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    let Ok(op) = Bytecode::try_from_u8(node.bytecode()) else {
        return false;
    };
    use Bytecode::*;
    let receiver_is_map = |n: &FitIR| {
        slot_get_index(n, policy)
            .map(|i| is_map_slot(slot.get(i as usize).copied().unwrap_or(SlotTy::None)))
            .unwrap_or(false)
    };
    match op {
        NEWMAP | PACKMAP => true,
        // mutation ops yield the receiver map (return_value=1); the admitted
        // consumer is the statement drop position (plan intercepts the arm)
        INSERT | REMOVE | ITEMSET => node
            .as_triple()
            .map(|t| receiver_is_map(&*t.subx))
            .or_else(|| node.as_double().map(|d| receiver_is_map(&*d.subx)))
            .unwrap_or(false),
        MERGE => node
            .as_double()
            .map(|d| receiver_is_map(&*d.subx))
            .unwrap_or(false),
        GET | GET0 | GET1 | GET2 | GET3 => slot_get_index(node, policy)
            .map(|i| is_map_slot(slot.get(i as usize).copied().unwrap_or(SlotTy::None)))
            .unwrap_or(false),
        CHOOSE | IRIFR => node
            .as_triple()
            .map(|t| {
                expr_is_map_valued(&*t.suby, slot, policy)
                    || expr_is_map_valued(&*t.subz, slot, policy)
            })
            .unwrap_or(false),
        IRLIST | IRLISTR | IRBLOCK | IRBLOCKR => node
            .as_array()
            .filter(|_| hr)
            .and_then(|a| a.subs.last())
            .map(|s| expr_is_map_valued(&**s, slot, policy))
            .unwrap_or(false),
        _ => false,
    }
}

/// the plain `GET <list slot>` form — the container-value expression
/// every generic list consumer (TAKEFIRST/TAKELAST, MERGE, INSERT, REMOVE,
/// KEYS/VALUES, the list EQ/ordered faces, list casts, XOP old values and
/// the CHOOSE arms) accepts as an operand. Every other list-valued
/// expression form keeps the opcode-named compile reject (B-family: the
/// interpreter accepts more shapes than the kernel lowers).
pub(crate) fn list_slot_get(
    node: &FitIR,
    slot: &[SlotTy],
    policy: &chain_policy::ChainPolicy,
) -> Option<usize> {
    // A wrapper over a slot GET (`q as list`, the L1-typed alias)
    // views as the GET itself.
    if let Some(inner) = node.expanded() {
        return list_slot_get(inner, slot, policy);
    }
    if !matches!(
        Bytecode::try_from_u8(node.bytecode()).ok(),
        Some(Bytecode::GET)
            | Some(Bytecode::GET0)
            | Some(Bytecode::GET1)
            | Some(Bytecode::GET2)
            | Some(Bytecode::GET3)
    ) {
        return None;
    }
    slot_get_index(node, policy)
        .map(|i| i as usize)
        .filter(|i| matches!(slot.get(*i), Some(SlotTy::List)))
}

/// the container-VALUE source forms an admitted PUT may bind. Every
/// one of them names a slot whose arena object is the value the
/// interpreter's PUT stores (the `Rc` clone):
///
///   * `var m = l`                GET of a list slot        -> Alias
///   * `var m = clone(l)`         CLONE of a list slot      -> Clone
///   * `var m = append(l, v)`     receiver-yielding mutation
///     (APPEND / CLEAR / ITEMSET / INSERT / REMOVE / MERGE)  -> Mutation
///   * `var m = choose(c, a, b)`  both arms list GETs       -> Choose
///   * `var m = keys(l)` / values(l) — always faults 83     -> Trap83
///
/// Anything else that is list-valued (`[l]`, a cast of a list, an ordered
/// compare) is not a storable container value here and keeps the
/// historical reject.
#[derive(Clone, Copy)]
pub(crate) enum ListBindSrc {
    Alias(usize),
    Clone(usize),
    /// The receiver slot of a receiver-yielding mutation (the value is the
    /// receiver's shared object, after the mutation ran).
    Mutation(usize),
    /// Two arm slots; the descriptor is selected at run time.
    Choose(usize, usize),
    /// KEYS/VALUES on a list: the interpreter faults CompoOpNotMatch(83)
    /// before producing the fresh list, so the binding never stores.
    Trap83,
}

pub(crate) fn list_bind_src(
    node: &FitIR,
    slot: &[SlotTy],
    policy: &chain_policy::ChainPolicy,
) -> Option<ListBindSrc> {
    // A struct sideband over an admitted bind source (`q as list`
    // alias, a typed call result) views as the source itself.
    if let Some(inner) = node.expanded() {
        return list_bind_src(inner, slot, policy);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    use Bytecode::*;
    match op {
        CLONE => {
            let n = node.as_single()?;
            list_slot_get(&*n.subx, slot, policy).map(ListBindSrc::Clone)
        }
        GET | GET0 | GET1 | GET2 | GET3 => {
            list_slot_get(node, slot, policy).map(ListBindSrc::Alias)
        }
        APPEND | REMOVE | MERGE => {
            let n = node.as_double()?;
            list_slot_get(&*n.subx, slot, policy).map(ListBindSrc::Mutation)
        }
        CLEAR => {
            let n = node.as_single()?;
            list_slot_get(&*n.subx, slot, policy).map(ListBindSrc::Mutation)
        }
        INSERT | ITEMSET => {
            let n = node.as_triple()?;
            list_slot_get(&*n.subx, slot, policy).map(ListBindSrc::Mutation)
        }
        KEYS | VALUES => {
            let n = node.as_single()?;
            list_slot_get(&*n.subx, slot, policy).map(|_| ListBindSrc::Trap83)
        }
        CHOOSE => {
            let n = node.as_triple()?;
            let a = list_slot_get(&*n.suby, slot, policy)?;
            let b = list_slot_get(&*n.subz, slot, policy)?;
            Some(ListBindSrc::Choose(a, b))
        }
        _ => None,
    }
}

/// does this expression subtree reference the given slot at
/// all (any GET, directly or as a list-op receiver)? Every reference to a
/// list flows through a GET node, so a plain GET-index descent is the
/// complete predicate. The pair recognizer refuses receiver references in
/// the index and value expressions: the interpreter evaluates them AFTER
/// the remove executed (shifted view — doc 75 E6 k6 probe; `length(l)`
/// mid-pair differs, `l[..]` reads the shifted element).
pub(crate) fn expr_touches_slot(
    node: &FitIR,
    s: usize,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    // struct wrappers hide their slot reads (a field read's GET
    // lives inside `read`) — the receiver-free pair discipline must see
    // them.
    if let Some(inner) = node.expanded() {
        return expr_touches_slot(inner, s, policy);
    }
    if slot_get_index(node, policy)
        .map(|i| i as usize == s)
        .unwrap_or(false)
    {
        return true;
    }
    children(node)
        .into_iter()
        .any(|c| expr_touches_slot(c, s, policy))
}

/// does this expression subtree contain statement-form nodes?
/// A pair's index/value subtrees must be pure expression forms: the
/// statement numbering cursor (`web_idx`, `WebWalk::walk_stmt`) counts
/// nested statement nodes, and the subsumed INSERT skips its dispatch —
/// any statement form inside would desync the numbering.
pub(crate) fn expr_has_stmt_form(node: &FitIR) -> bool {
    // A struct wrapper's inner block/IRLIST IS a statement form
    // (decode guards are statement-shaped blocks) — the statement-numbering
    // cursor discipline must see it.
    if let Some(inner) = node.expanded() {
        return expr_has_stmt_form(inner);
    }
    let Ok(op) = Bytecode::try_from_u8(node.bytecode()) else {
        return false;
    };
    if matches!(
        op,
        Bytecode::IRLIST
            | Bytecode::IRLISTR
            | Bytecode::IRBLOCK
            | Bytecode::IRBLOCKR
            | Bytecode::IRIF
            | Bytecode::IRWHILE
    ) {
        return true;
    }
    children(node).into_iter().any(expr_has_stmt_form)
}

/// The receiver slot of an admitted list op (ITEMGET/APPEND/CLEAR/LENGTH/
/// HASKEY): the receiver must be a plain GET of a List-typed slot. Every
/// other receiver form (a fresh literal, a bytes read, a computed value)
/// keeps the historical reject — the canonical subset text naming the op,
/// which the fitshc boundary (kernel.rs OP_CONSTRUCT) translates.
pub(crate) fn list_receiver_slot(
    node: &FitIR,
    slot: &[SlotTy],
    op: Bytecode,
    policy: &chain_policy::ChainPolicy,
) -> Ret<usize> {
    // A struct wrapper over the receiver GET views as the GET.
    if let Some(inner) = node.expanded() {
        return list_receiver_slot(inner, slot, op, policy);
    }
    match slot_get_index(node, policy)
        .filter(|i| matches!(slot.get(*i as usize), Some(SlotTy::List)))
    {
        Some(i) => Ok(i as usize),
        None => fail!(
            reason = LowerReject::Opcode(op),
            "rv64 lower: opcode {op:?} is outside the translatable kernel subset"
        ),
    }
}

/// the receiver of a READ-ONLY list consumer (ITEMGET/LENGTH/HASKEY)
/// — admits both the uint-element class and the map-produced Bytes class.
pub(crate) fn list_any_receiver_slot(
    node: &FitIR,
    slot: &[SlotTy],
    op: Bytecode,
    policy: &chain_policy::ChainPolicy,
) -> Ret<usize> {
    // A struct wrapper over the receiver GET views as the GET
    // (a `q.x` field read lowers to ITEMGET over the base GET).
    if let Some(inner) = node.expanded() {
        return list_any_receiver_slot(inner, slot, op, policy);
    }
    match slot_get_index(node, policy).filter(|i| {
        slot.get(*i as usize)
            .map(|t| is_list_slot(*t))
            .unwrap_or(false)
    }) {
        Some(i) => Ok(i as usize),
        None => fail!(
            reason = LowerReject::Opcode(op),
            "rv64 lower: opcode {op:?} is outside the translatable kernel subset"
        ),
    }
}

/// the receiver of a MAP consumer — must be a plain GET of a map slot.
pub(crate) fn map_receiver_slot(
    node: &FitIR,
    slot: &[SlotTy],
    op: Bytecode,
    policy: &chain_policy::ChainPolicy,
) -> Ret<usize> {
    // struct wrapper transparency (same face as the list receivers).
    if let Some(inner) = node.expanded() {
        return map_receiver_slot(inner, slot, op, policy);
    }
    match slot_get_index(node, policy).filter(|i| {
        slot.get(*i as usize)
            .map(|t| is_map_slot(*t))
            .unwrap_or(false)
    }) {
        Some(i) => Ok(i as usize),
        None => fail!(
            reason = LowerReject::Opcode(op),
            "rv64 lower: opcode {op:?} is outside the translatable kernel subset \
             (the receiver must be a map variable)"
        ),
    }
}

/// the receiver slot of a BUFSET — a local BYTES slot. An Input
/// receiver (`data`) is rejected by name: the interpreter's bufset mutates
/// a fresh extract copy, which has no observable effect and no rv64 need.
pub(crate) fn bytes_receiver_slot(
    node: &FitIR,
    slot: &[SlotTy],
    op: Bytecode,
    policy: &chain_policy::ChainPolicy,
) -> Ret<usize> {
    // struct wrapper transparency (a value-form field write's BUFSET
    // receiver may arrive wrapped).
    if let Some(inner) = node.expanded() {
        return bytes_receiver_slot(inner, slot, op, policy);
    }
    match slot_get_index(node, policy) {
        Some(i) if matches!(slot.get(i as usize), Some(SlotTy::Bytes)) => Ok(i as usize),
        Some(i) if matches!(slot.get(i as usize), Some(SlotTy::Input)) => fail!(
            reason = LowerReject::Opcode(op),
            "rv64 lower: opcode {op:?} is outside the translatable kernel subset \
             (the receiver is the read-only input parameter — copy it into a local \
             first, e.g. `var t = data`, then {op:?} into that)"
        ),
        _ => fail!(
            reason = LowerReject::Opcode(op),
            "rv64 lower: opcode {op:?} is outside the translatable kernel subset \
             (the receiver must be a bytes variable)"
        ),
    }
}
