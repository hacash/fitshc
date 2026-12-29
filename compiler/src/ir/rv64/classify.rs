use super::*;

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

/// Every child of `node` in evaluation order.
pub(crate) fn children(node: &FitIR) -> Vec<&FitIR> {
    match node {
        FitIR::Ext(ext) => ext.children(),
        _ => node.children(),
    }
}

/// Inspect a typed wrapper's lowered operation. Preserve the wrapper's own
/// hasretval() when determining its stack effect. For example, a decode guard
/// has a statement-shaped body that nevertheless keeps one value.
pub(crate) fn shape_view(node: &FitIR) -> &FitIR {
    if let Some(w) = node.as_typed() {
        return shape_view(&*w.node);
    }
    // A named-constant reference delegates its whole shape to the
    // const's push+cast chain (byte-transparent marker).
    if let Some(cr) = node.as_const_ref() {
        return shape_view(&*cr.node);
    }
    if let Some(f) = node.as_field_read() {
        return shape_view(&*f.read);
    }
    node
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
/// NEWLIST leaf) or `[e0..eN-1]` (the `[elements…, count, PACKLIST]` IRLIST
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
    if let Some(w) = node.as_wrap_one() {
        return list_create_src(&*w.node, policy);
    }
    // A struct creation is IRNodeTyped(IRList[elems…, N, PACKLIST])
    // — the wrapper view exposes the creation shape (the PUT arm routes a
    // `var q = ref S { .. }` binding through the same PackList path as a
    // plain list literal).
    if let Some(n) = node.as_typed() {
        return list_create_src(&*n.node, policy);
    }
    if let Some(f) = node.as_field_read() {
        return list_create_src(&*f.read, policy);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    match op {
        Bytecode::NEWLIST => {
            node.as_leaf()?;
            Some(ListCreate::NewList)
        }
        Bytecode::IRLIST => {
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
        // non-leaf subs (every element is one) just fail this position —
        // the scan continues, it does NOT abort the function
        let Some(pack) = subs[j].as_leaf() else {
            continue;
        };
        if pack.inst != Bytecode::PACKLIST {
            continue;
        }
        let Some(cat) = subs[j + 1].as_leaf() else {
            continue;
        };
        if cat.inst != Bytecode::ITEMCAT {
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
    if node.as_empty().is_some() {
        return Some(0);
    }
    // A fold-shaped construction array nets +1 (the folded
    // bytes value) — a NESTED construction as another fold's field
    // value (Wrap { p: Point { .. }, .. }); the inner fold evaluates
    // through the same emit path and yields exactly one descriptor
    if let Some(arr) = node.as_array()
        && arr.inst == Bytecode::IRLIST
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
            GET => Some(inner + 1),
            PUT => Some(inner - 1),
            _ => None,
        };
    }
    if node.as_param1().is_some() {
        return match op {
            PU8 | PU16 => Some(1),
            GET => Some(1),
            DUPN | ROLL => Some(0),
            _ => None,
        };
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
    // bare leaves: the stack-machine ops the producers emit
    if node.as_leaf().is_some() {
        return match op {
            P0 | P1 | P2 | P3 | PTRUE | PFALSE | DUP => Some(1),
            GET0 | GET1 | GET2 | GET3 => Some(1),
            SWAP => Some(0),
            CAT | BYTE | POP | AST | REQ | ADD | SUB | MUL | DIV | EQ | NEQ | LT | LE | GT | GE => {
                Some(-1)
            }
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

/// S1 + B3 (S5 residue): the body-level A-family decode guard block
/// — the `as`-decode twin of `GuardSite::Entry`'s FIXED-layout
/// sequence (expr.rs): the head `[wire; DUP; SIZE∅; PU8 size; EQ; AST∅]`
/// (6 subs; the producers push the size as PU8/PU16 and the assert tail as
/// a noret single over Empty), then at FULL strength (L2+, registration
/// row A) zero or more eager address-CTO units
/// `[DUP; PU8 off; PU8 21; CUT; CTO p1-hr Address; POP∅]` (6 each) and
/// zero or more bool normalization units
/// `[DUP; PU8 off; PU8 1; CUT; PU8 0; BYTE; PU8 1; LE∅∅; AST∅]` (9 each).
/// The guard validates the wire in place: its VALUE is the input wire
/// itself (the wrapper IRNodeTyped carries hrtv). The varlen temp-slot
/// walk stays outside this recognizer (the S5 walk family) — it refuses
/// and the array falls to the directed boundary reject.
pub(crate) fn decode_guard_block_parts<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<(&'a FitIR, u64, Vec<u64>, Vec<u64>)> {
    let arr = node.as_array()?;
    if !matches!(
        arr.inst,
        Bytecode::IRLIST | Bytecode::IRBLOCK | Bytecode::IRBLOCKR
    ) || arr.subs.len() < 6
    {
        return None;
    }
    let v = &*arr.subs[0];
    if !arr.subs[1]
        .as_leaf()
        .map(|l| l.inst == Bytecode::DUP)
        .unwrap_or(false)
    {
        return None;
    }
    if !arr.subs[2]
        .as_single()
        .map(|sg| sg.inst == Bytecode::SIZE && sg.subx.as_empty().is_some())
        .unwrap_or(false)
    {
        return None;
    }
    let size = crate::lang::ir_literal_value(&*arr.subs[3], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok())
        .and_then(|v| u64::try_from(v).ok())?;
    // the EQ is the stack-machine compare encoded as a Double over two
    // empties (eq_node, expr.rs) — the empties are operand slots the
    // stack fills at run time
    if !arr.subs[4]
        .as_double()
        .map(|d| {
            d.inst == Bytecode::EQ && d.subx.as_empty().is_some() && d.suby.as_empty().is_some()
        })
        .unwrap_or(false)
    {
        return None;
    }
    if arr.subs[5].bytecode() != Bytecode::AST as u8 || arr.subs[5].hasretval() {
        return None;
    }
    let literal = |j: usize| -> Option<u64> {
        crate::lang::ir_literal_value(&*arr.subs[j], policy)
            .ok()
            .flatten()
            .and_then(|v| v.extract_u128().ok())
            .and_then(|v| u64::try_from(v).ok())
    };
    let is_leaf = |j: usize, inst: Bytecode| -> bool {
        arr.subs
            .get(j)
            .and_then(|s| s.as_leaf())
            .map(|l| l.inst == inst)
            .unwrap_or(false)
    };
    let noret_ast = |j: usize| -> bool {
        arr.subs
            .get(j)
            .map(|s| s.bytecode() == Bytecode::AST as u8 && !s.hasretval())
            .unwrap_or(false)
    };
    // eager address-CTO units (full strength, L2+ — §9.6=A): the CUT slice
    // width must be exactly an address (the CTO re-checks 21 at run time;
    // any other declared width could never pass)
    let mut addrs: Vec<u64> = Vec::new();
    let mut j = 6;
    while is_leaf(j, Bytecode::DUP) {
        let off = literal(j + 1)?;
        let w = literal(j + 2)?;
        if w == 1 {
            // the bool units follow (the builder emits addresses first) —
            // hand the run over to the bool walk
            break;
        }
        if w != field::Address::SIZE as u64 {
            return None; // neither an address nor a bool unit — refuse
        }
        if !is_leaf(j + 3, Bytecode::CUT) {
            return None;
        }
        if !arr
            .subs
            .get(j + 4)
            .and_then(|s| s.as_param1_single())
            .map(|p| {
                p.inst == Bytecode::CTO
                    && p.hrtv
                    && p.para == crate::ValueTy::Address as u8
                    && p.subx.as_empty().is_some()
            })
            .unwrap_or(false)
        {
            return None;
        }
        if !is_leaf(j + 5, Bytecode::POP) {
            return None;
        }
        addrs.push(off);
        j += 6;
    }
    // bool normalization units (full strength, L2+)
    let mut bools: Vec<u64> = Vec::new();
    while is_leaf(j, Bytecode::DUP) {
        let off = literal(j + 1)?;
        let w = literal(j + 2)?;
        if w != 1 {
            return None; // a bool leaf is one canonical byte
        }
        if !is_leaf(j + 3, Bytecode::CUT)
            || literal(j + 4) != Some(0)
            || !is_leaf(j + 5, Bytecode::BYTE)
            || literal(j + 6) != Some(1)
        {
            return None;
        }
        if !arr
            .subs
            .get(j + 7)
            .and_then(|s| s.as_double())
            .map(|d| {
                d.inst == Bytecode::LE && d.subx.as_empty().is_some() && d.suby.as_empty().is_some()
            })
            .unwrap_or(false)
        {
            return None;
        }
        if !noret_ast(j + 8) {
            return None;
        }
        bools.push(off);
        j += 9;
    }
    if j != arr.subs.len() {
        return None; // nothing trailing the modeled units
    }
    Some((v, size, addrs, bools))
}

/// R5 (+ the B3 S5 residue): the injected ENTRY decode guard run
/// (GuardSite::Entry, FIXED layout) at subs[i] — the kernel
/// parameter's guard (armed at L3 only, ruling IV-1):
/// `[GET k; DUP; SIZE∅; PU8 n; EQ∅∅; AST∅]` (the C1/D-S12 total == W
/// check, 6 subs) followed by ZERO OR MORE eager address-CTO units
/// `[DUP; PU8 off; PU8 21; CUT; CTO p1-hr Address; POP∅]` (6 each — the
/// §9.6=A eager version check; the slice width must be exactly an
/// address), then ZERO OR MORE bool normalization units
/// `[DUP; PU8 off; PU8 1; CUT; PU8 0; BYTE; PU8 1; LE∅∅; AST∅]` (9 each —
/// the field byte must be canonical 0/1), then the tail `[POP]` (1).
/// Returns (declared size, the address fields' offsets, the bool fields'
/// offsets, consumed sub count).
pub(crate) fn entry_guard_run_parts(
    subs: &[Box<FitIR>],
    i: usize,
    policy: &chain_policy::ChainPolicy,
) -> Option<(u64, Vec<u64>, Vec<u64>, usize)> {
    let is_leaf = |j: usize, inst: Bytecode| -> bool {
        subs.get(j)
            .and_then(|s| s.as_leaf())
            .map(|l| l.inst == inst)
            .unwrap_or(false)
    };
    let is_empty_single = |j: usize, inst: Bytecode| -> bool {
        subs.get(j)
            .and_then(|s| s.as_single())
            .map(|sg| sg.inst == inst && sg.subx.as_empty().is_some())
            .unwrap_or(false)
    };
    let is_empty_double = |j: usize, inst: Bytecode| -> bool {
        subs.get(j)
            .and_then(|s| s.as_double())
            .map(|d| d.inst == inst && d.subx.as_empty().is_some() && d.suby.as_empty().is_some())
            .unwrap_or(false)
    };
    let is_noret_ast = |j: usize| -> bool {
        subs.get(j)
            .map(|s| s.bytecode() == Bytecode::AST as u8 && !s.hasretval())
            .unwrap_or(false)
    };
    let literal = |j: usize| -> Option<u64> {
        let node: &FitIR = subs.get(j)?.as_ref();
        crate::lang::ir_literal_value(node, policy)
            .ok()
            .flatten()
            .and_then(|v| v.extract_u128().ok())
            .and_then(|v| u64::try_from(v).ok())
    };
    // head: the slot GET (GET0..3 leaf variants or the high-slot Param1)
    match subs.get(i)? {
        s => {
            let view = fuse_unwrap(&**s);
            let known = view
                .as_leaf()
                .map(|l| {
                    matches!(
                        l.inst,
                        Bytecode::GET0 | Bytecode::GET1 | Bytecode::GET2 | Bytecode::GET3
                    )
                })
                .unwrap_or(false)
                || view
                    .as_param1_single()
                    .map(|p| p.inst == Bytecode::GET)
                    .unwrap_or(false);
            if !known {
                return None;
            }
        }
    }
    let mut j = i + 1;
    if !is_leaf(j, Bytecode::DUP) {
        return None;
    }
    j += 1;
    if !is_empty_single(j, Bytecode::SIZE) {
        return None;
    }
    j += 1;
    let size = literal(j)?;
    if size == 0 || size > 65535 {
        return None;
    }
    j += 1;
    if !is_empty_double(j, Bytecode::EQ) {
        return None;
    }
    j += 1;
    if !is_noret_ast(j) {
        return None;
    }
    j += 1;
    // eager address-CTO units (§9.6=A; the L3 boundary) — the CUT slice
    // width must be exactly an address (the CTO re-checks 21 at run time;
    // any other declared width could never pass)
    let mut addrs: Vec<u64> = Vec::new();
    while is_leaf(j, Bytecode::DUP) {
        let off = literal(j + 1)?;
        let w = literal(j + 2)?;
        if w == 1 {
            // the bool units follow (the builder emits addresses first) —
            // hand the run over to the bool walk
            break;
        }
        if w != field::Address::SIZE as u64 {
            return None; // neither an address nor a bool unit — refuse
        }
        if !is_leaf(j + 3, Bytecode::CUT) {
            return None;
        }
        if !subs
            .get(j + 4)
            .and_then(|s| s.as_param1_single())
            .map(|p| {
                p.inst == Bytecode::CTO
                    && p.hrtv
                    && p.para == crate::ValueTy::Address as u8
                    && p.subx.as_empty().is_some()
            })
            .unwrap_or(false)
        {
            return None;
        }
        if !is_leaf(j + 5, Bytecode::POP) {
            return None;
        }
        addrs.push(off);
        j += 6;
    }
    // bool normalization units (C5-4; the L2+ constant domain)
    let mut bools: Vec<u64> = Vec::new();
    while is_leaf(j, Bytecode::DUP) {
        let off = literal(j + 1)?;
        let w = literal(j + 2)?;
        if w != 1 {
            return None; // a bool leaf is one canonical byte
        }
        if !is_leaf(j + 3, Bytecode::CUT)
            || literal(j + 4) != Some(0)
            || !is_leaf(j + 5, Bytecode::BYTE)
            || literal(j + 6) != Some(1)
            || !is_empty_double(j + 7, Bytecode::LE)
            || !is_noret_ast(j + 8)
        {
            return None;
        }
        bools.push(off);
        j += 9;
    }
    if !is_leaf(j, Bytecode::POP) {
        return None;
    }
    j += 1;
    Some((size, addrs, bools, j - i))
}

/// the assembly's assert tail at subs[i] — the dynamic-total
/// check the parser appends behind the ITEMCAT on the merged branch
/// (`DUP; SIZE∅; PU8 255; LE∅∅; AST∅`, 5 subs; the compile-proven
/// static-total case elides it). Pure stack ops — no slot events; the
/// fold consumes the run with one runtime compare against the folded
/// wire's length (the AST's interpreter fault is assert(1)).
pub(crate) fn assembly_assert_tail(
    subs: &[Box<FitIR>],
    i: usize,
    policy: &chain_policy::ChainPolicy,
) -> bool {
    if i + 5 > subs.len() {
        return false;
    }
    if !subs[i]
        .as_leaf()
        .map(|l| l.inst == Bytecode::DUP)
        .unwrap_or(false)
    {
        return false;
    }
    if !subs[i + 1]
        .as_single()
        .map(|sg| sg.inst == Bytecode::SIZE && sg.subx.as_empty().is_some())
        .unwrap_or(false)
    {
        return false;
    }
    let n = crate::lang::ir_literal_value(&*subs[i + 2], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok());
    if n != Some(255) {
        return false;
    }
    if !subs[i + 3]
        .as_double()
        .map(|d| {
            d.inst == Bytecode::LE && d.subx.as_empty().is_some() && d.suby.as_empty().is_some()
        })
        .unwrap_or(false)
    {
        return false;
    }
    subs[i + 4].bytecode() == Bytecode::AST as u8 && !subs[i + 4].hasretval()
}

/// The D-S18 frame segment at subs[i]: the exact 5-shape unit the varlen
/// producers emit — `DUP; SIZE∅; CU8∅; SWAP; CAT` (the SIZE/CU8 singles
/// carry the push_empty sub).
pub(crate) fn ds18_frame_segment(subs: &[Box<FitIR>], i: usize) -> bool {
    if i + 5 > subs.len() {
        return false;
    }
    if !subs[i]
        .as_leaf()
        .map(|l| l.inst == Bytecode::DUP)
        .unwrap_or(false)
    {
        return false;
    }
    for (k, inst) in [(1usize, Bytecode::SIZE), (2usize, Bytecode::CU8)] {
        if !subs[i + k]
            .as_single()
            .map(|sg| sg.inst == inst && sg.subx.as_empty().is_some())
            .unwrap_or(false)
        {
            return false;
        }
    }
    if !subs[i + 3]
        .as_leaf()
        .map(|l| l.inst == Bytecode::SWAP)
        .unwrap_or(false)
    {
        return false;
    }
    subs[i + 4]
        .as_leaf()
        .map(|l| l.inst == Bytecode::CAT)
        .unwrap_or(false)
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
        // a bare stack-machine leaf (or an empty-sub single) outside a
        // segment is a producer this fold does not interpret
        let view = fuse_unwrap(&*subs[i]);
        let bare_stack_leaf = view.as_leaf().is_some()
            && matches!(
                Bytecode::try_from_u8(view.bytecode()),
                Ok(Bytecode::CAT)
                    | Ok(Bytecode::BYTE)
                    | Ok(Bytecode::SWAP)
                    | Ok(Bytecode::DUP)
                    | Ok(Bytecode::POP)
                    | Ok(Bytecode::ITEMGET)
            );
        let empty_single = view.as_single().is_some()
            && view
                .as_single()
                .map(|sg| sg.subx.as_empty().is_some())
                .unwrap_or(false);
        if bare_stack_leaf || empty_single {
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
/// IRLIST wrapper built by `expr.rs parse_map_literal`; `count` is the
/// TOTAL item count = 2 × pairs). Returns the item array + count.
pub(crate) enum MapCreate<'a> {
    NewMap,
    PackMap { arr: &'a IRNodeArray, n: u64 },
}

pub(crate) fn map_create_src<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<MapCreate<'a>> {
    if let Some(w) = node.as_wrap_one() {
        return map_create_src(&*w.node, policy);
    }
    // same wrapper transparency as list_create_src.
    if let Some(n) = node.as_typed() {
        return map_create_src(&*n.node, policy);
    }
    if let Some(f) = node.as_field_read() {
        return map_create_src(&*f.read, policy);
    }
    let op = Bytecode::try_from_u8(node.bytecode()).ok()?;
    match op {
        Bytecode::NEWMAP => {
            node.as_leaf()?;
            Some(MapCreate::NewMap)
        }
        Bytecode::IRLIST => {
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
    if let Some(c) = node.as_compound() {
        let crate::ir::CompoundKind::Item {
            value,
            receiver,
            index,
        } = &c.kind
        else {
            return None;
        };
        crate::lang::compound::assign_symbol(c.op)?;
        return Some((value, receiver, index, c.op));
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
    if tail.inst != Bytecode::POP || tail.hrtv {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], op))
}

/// Read the same compact update from semantic FitIR and lifted VmIR.
/// Keep this path separate from the wide fragment. In particular XOP on a
/// list evaluates its integer RHS before the runtime fault, whereas a wide
/// fragment on a list has always been rejected by the RV64 frontend.
pub(crate) fn compact_local_update(node: &FitIR) -> Option<(&FitIR, u8, LxOp)> {
    if let Some(c) = node.as_compound() {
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
    if let Some(c) = node.as_compound() {
        let crate::ir::CompoundKind::Local { slot, value } = &c.kind else {
            return None;
        };
        if *slot < crate::lang::compound::LOCAL_COMPOUND_XOP_LIMIT {
            return None;
        }
        crate::lang::compound::assign_symbol(c.op)?;
        return Some((value, *slot, c.op));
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
    let set = arr.subs[3].as_leaf()?;
    // push_inst leaves carry hrtv=true (ITEMSET yields the receiver); the
    // trailing POP is the explicit noret discard.
    if set.inst != Bytecode::ITEMSET || !set.hrtv {
        return None;
    }
    let tail = arr.subs[4].as_leaf()?;
    if tail.inst != Bytecode::POP || tail.hrtv {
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
    let dupn = arr.subs[3].as_param1()?;
    if dupn.inst != Bytecode::DUPN || dupn.para != 2 || !dupn.hrtv {
        return None;
    }
    let get = arr.subs[4].as_leaf()?;
    if get.inst != Bytecode::ITEMGET || !get.hrtv {
        return None;
    }
    let roll = arr.subs[5].as_param1()?;
    if roll.inst != Bytecode::ROLL || roll.para != 3 || !roll.hrtv {
        return None;
    }
    // subs[6]: the arithmetic leaf (ADD/SUB/MUL/DIV)
    let aop = arr.subs[6].as_leaf().map(|l| l.inst).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    let set = arr.subs[7].as_leaf()?;
    if set.inst != Bytecode::ITEMSET || !set.hrtv {
        return None;
    }
    let tail = arr.subs[8].as_leaf()?;
    if tail.inst != Bytecode::POP || tail.hrtv {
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
    let set = arr.subs[3].as_leaf()?;
    if set.inst != Bytecode::BUFSET || !set.hrtv {
        return None;
    }
    let put = arr.subs[4].as_param1_single()?;
    if put.inst != Bytecode::PUT {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], put.para))
}

/// the value-form field compound `p.x op= v` — the D-S16 chain
/// `[v; GET p; PU8 off; DUPN 2; read…; ROLL 3; op; BUFSET; PUT p]` (expr.rs
/// assign_field's compound arm). The read form is width-shaped:
/// `{BYTE}` (u8) | `{PU8 len; CUT}` (bool) | `{PU8 len; CUT; cast}` (other
/// uints) — 9/10/11 subs. Returns (value, receiver, ost, put_slot, aop).
pub(crate) fn value_field_compound_stmt_parts(
    node: &FitIR,
) -> Option<(&FitIR, &FitIR, &FitIR, u8, Bytecode)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || !(9..=11).contains(&arr.subs.len()) {
        return None;
    }
    let n = arr.subs.len();
    // shuffle leaves: DUPN 2 after the offset literal, ROLL 3 before the op
    let dupn = arr.subs[3].as_param1()?;
    if dupn.inst != Bytecode::DUPN || dupn.para != 2 || !dupn.hrtv {
        return None;
    }
    let roll = arr.subs[n - 4].as_param1()?;
    if roll.inst != Bytecode::ROLL || roll.para != 3 || !roll.hrtv {
        return None;
    }
    // read form: {BYTE} | {PU8 len, CUT} | {PU8 len, CUT, cast}
    let byte_form = arr.subs[4]
        .as_leaf()
        .map(|l| l.inst == Bytecode::BYTE)
        .unwrap_or(false);
    let cut_form = arr.subs[4]
        .as_param1()
        .filter(|p| matches!(p.inst, Bytecode::PU8 | Bytecode::PU16))
        .is_some()
        && arr.subs[5]
            .as_leaf()
            .map(|l| l.inst == Bytecode::CUT)
            .unwrap_or(false);
    let read_len = match (byte_form, cut_form, n) {
        (true, false, 9) => 1usize,
        (false, true, 10) | (false, true, 11) => 2usize,
        _ => return None,
    };
    if n == 11 {
        // the third read sub is a cast leaf (CU8/CU16/CU32/CU64 family)
        let is_cast = arr.subs[6]
            .as_single()
            .map(|s| {
                matches!(
                    s.inst,
                    Bytecode::CU8
                        | Bytecode::CU16
                        | Bytecode::CU32
                        | Bytecode::CU64
                        | Bytecode::CU128
                )
            })
            .unwrap_or(false);
        if !is_cast {
            return None;
        }
    }
    let _ = read_len;
    let aop = arr.subs[n - 3].as_leaf().map(|l| l.inst).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    let set = arr.subs[n - 2].as_leaf()?;
    if set.inst != Bytecode::BUFSET || !set.hrtv {
        return None;
    }
    let put = arr.subs[n - 1].as_param1_single()?;
    if put.inst != Bytecode::PUT {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], put.para, aop))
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
    let dupn = arr.subs[2].as_param1()?;
    if dupn.inst != Bytecode::DUPN || dupn.para != 2 || !dupn.hrtv {
        return None;
    }
    let get = arr.subs[3].as_leaf()?;
    if get.inst != Bytecode::ITEMGET || !get.hrtv {
        return None;
    }
    let off = crate::lang::ir_literal_value(&*arr.subs[4], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok())
        .and_then(|v| u64::try_from(v).ok())?;
    let bufset = arr.subs[6].as_leaf()?;
    if bufset.inst != Bytecode::BUFSET || !bufset.hrtv {
        return None;
    }
    let set = arr.subs[7].as_leaf()?;
    if set.inst != Bytecode::ITEMSET || !set.hrtv {
        return None;
    }
    let tail = arr.subs[8].as_leaf()?;
    if tail.inst != Bytecode::POP || tail.hrtv {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[5], off))
}

/// the value-container field compound `coll[i].x op= v` — the
/// D-S16 chain (expr.rs assign_field's ItemGet base compound):
/// `[v; coll; idx; DUPN 2; ITEMGET; PU8 off; DUPN 2; read…; ROLL 5; op;
/// BUFSET; ITEMSET; POP]` — the read form is width-shaped (`{BYTE}` u8 |
/// `{PU8 len; CUT}` bool | `{PU8 len; CUT; cast}` uints) — 13/14/15 subs.
/// Returns (value, coll, idx, off, aop).
pub(crate) fn item_field_compound_stmt_parts<'a>(
    node: &'a FitIR,
    policy: &chain_policy::ChainPolicy,
) -> Option<(&'a FitIR, &'a FitIR, &'a FitIR, u64, Bytecode)> {
    let arr = node.as_array()?;
    if arr.inst != Bytecode::IRLIST || !(13..=15).contains(&arr.subs.len()) {
        return None;
    }
    let n = arr.subs.len();
    let dupn = arr.subs[3].as_param1()?;
    if dupn.inst != Bytecode::DUPN || dupn.para != 2 || !dupn.hrtv {
        return None;
    }
    let get = arr.subs[4].as_leaf()?;
    if get.inst != Bytecode::ITEMGET || !get.hrtv {
        return None;
    }
    let off = crate::lang::ir_literal_value(&*arr.subs[5], policy)
        .ok()
        .flatten()
        .and_then(|v| v.extract_u128().ok())
        .and_then(|v| u64::try_from(v).ok())?;
    let dupn2 = arr.subs[6].as_param1()?;
    if dupn2.inst != Bytecode::DUPN || dupn2.para != 2 || !dupn2.hrtv {
        return None;
    }
    // read form at 7..
    let byte_form = arr.subs[7]
        .as_leaf()
        .map(|l| l.inst == Bytecode::BYTE)
        .unwrap_or(false);
    let cut_form = arr.subs[7]
        .as_param1()
        .filter(|p| matches!(p.inst, Bytecode::PU8 | Bytecode::PU16))
        .is_some()
        && arr.subs[8]
            .as_leaf()
            .map(|l| l.inst == Bytecode::CUT)
            .unwrap_or(false);
    match (byte_form, cut_form, n) {
        (true, false, 13) | (false, true, 14) | (false, true, 15) => {}
        _ => return None,
    }
    if n == 15 {
        // the third read sub is the cast leaf family
        let is_cast = arr.subs[9]
            .as_single()
            .map(|sg| {
                matches!(
                    sg.inst,
                    Bytecode::CU8
                        | Bytecode::CU16
                        | Bytecode::CU32
                        | Bytecode::CU64
                        | Bytecode::CU128
                )
            })
            .unwrap_or(false);
        if !is_cast {
            return None;
        }
    }
    let roll = arr.subs[n - 5].as_param1()?;
    if roll.inst != Bytecode::ROLL || roll.para != 5 || !roll.hrtv {
        return None;
    }
    let aop = arr.subs[n - 4].as_leaf().map(|l| l.inst).filter(|inst| {
        matches!(
            inst,
            Bytecode::ADD | Bytecode::SUB | Bytecode::MUL | Bytecode::DIV
        )
    })?;
    let bufset = arr.subs[n - 3].as_leaf()?;
    if bufset.inst != Bytecode::BUFSET || !bufset.hrtv {
        return None;
    }
    let set = arr.subs[n - 2].as_leaf()?;
    if set.inst != Bytecode::ITEMSET || !set.hrtv {
        return None;
    }
    let tail = arr.subs[n - 1].as_leaf()?;
    if tail.inst != Bytecode::POP || tail.hrtv {
        return None;
    }
    Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], off, aop))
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
    // wrapper declares hrtv=true over a statement-shaped inner block, so the
    // IRBLOCK/IRLIST arm below must consult the wrapper's own declaration.
    let hr = node.hasretval();
    if let Some(w) = node.as_wrap_one() {
        return expr_is_list_valued(&*w.node, slot, policy);
    }
    if let Some(n) = node.as_typed() {
        let inner = &*n.node;
        return expr_is_list_valued_inner(inner, slot, hr, policy);
    }
    if let Some(f) = node.as_field_read() {
        let read = &*f.read;
        return expr_is_list_valued_inner(read, slot, hr, policy);
    }
    expr_is_list_valued_inner(node, slot, hr, policy)
}

/// The wrapper-free body of `expr_is_list_valued` (`hr` = the ORIGINAL
/// node's retval declaration — an IRList array's own hasretval follows its
/// last sub, which lies for wrapper-declared keep-values).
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
        // hasretval=1) — at a block drop position it is the admitted
        // mutation statement form; in a value position the escape check
        // rejects the consumer, exactly like APPEND.
        ITEMSET => true,
        // remove/insert yield the receiver (bytecode metadata
        // hasretval=1) — a pair-marked node at a block drop position is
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
        IRLIST | IRBLOCK | IRBLOCKR if compound_assign_parts(node).is_some() => true,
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
        IRLIST | IRBLOCK | IRBLOCKR => node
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
    let hr = node.hasretval(); // the wrapper's honest declaration
    if let Some(w) = node.as_wrap_one() {
        return expr_is_map_valued(&*w.node, slot, policy);
    }
    if let Some(n) = node.as_typed() {
        return expr_is_map_valued_inner(&*n.node, slot, hr, policy);
    }
    if let Some(f) = node.as_field_read() {
        return expr_is_map_valued_inner(&*f.read, slot, hr, policy);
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
        // mutation ops yield the receiver map (hasretval=1); the admitted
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
        IRLIST | IRBLOCK | IRBLOCKR => node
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
    if let Some(w) = node.as_wrap_one() {
        return list_slot_get(&*w.node, slot, policy);
    }
    // A wrapper over a slot GET (`q as list`, the L1-typed alias)
    // views as the GET itself.
    if let Some(n) = node.as_typed() {
        return list_slot_get(&*n.node, slot, policy);
    }
    if let Some(f) = node.as_field_read() {
        return list_slot_get(&*f.read, slot, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return list_bind_src(&*w.node, slot, policy);
    }
    // A struct sideband over an admitted bind source (`q as list`
    // alias, a typed call result) views as the source itself.
    if let Some(n) = node.as_typed() {
        return list_bind_src(&*n.node, slot, policy);
    }
    if let Some(f) = node.as_field_read() {
        return list_bind_src(&*f.read, slot, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return expr_touches_slot(&*w.node, s, policy);
    }
    // struct wrappers hide their slot reads (a field read's GET
    // lives inside `read`) — the receiver-free pair discipline must see
    // them.
    if let Some(n) = node.as_typed() {
        return expr_touches_slot(&*n.node, s, policy);
    }
    if let Some(f) = node.as_field_read() {
        return expr_touches_slot(&*f.read, s, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return expr_has_stmt_form(&*w.node);
    }
    // A struct wrapper's inner block/IRLIST IS a statement form
    // (decode guards are statement-shaped blocks) — the statement-numbering
    // cursor discipline must see it.
    if let Some(n) = node.as_typed() {
        return expr_has_stmt_form(&*n.node);
    }
    if let Some(f) = node.as_field_read() {
        return expr_has_stmt_form(&*f.read);
    }
    let Ok(op) = Bytecode::try_from_u8(node.bytecode()) else {
        return false;
    };
    if matches!(
        op,
        Bytecode::IRLIST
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
    if let Some(w) = node.as_wrap_one() {
        return list_receiver_slot(&*w.node, slot, op, policy);
    }
    // A struct wrapper over the receiver GET views as the GET.
    if let Some(n) = node.as_typed() {
        return list_receiver_slot(&*n.node, slot, op, policy);
    }
    if let Some(f) = node.as_field_read() {
        return list_receiver_slot(&*f.read, slot, op, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return list_any_receiver_slot(&*w.node, slot, op, policy);
    }
    // A struct wrapper over the receiver GET views as the GET
    // (a `q.x` field read lowers to ITEMGET over the base GET).
    if let Some(n) = node.as_typed() {
        return list_any_receiver_slot(&*n.node, slot, op, policy);
    }
    if let Some(f) = node.as_field_read() {
        return list_any_receiver_slot(&*f.read, slot, op, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return map_receiver_slot(&*w.node, slot, op, policy);
    }
    // struct wrapper transparency (same face as the list receivers).
    if let Some(n) = node.as_typed() {
        return map_receiver_slot(&*n.node, slot, op, policy);
    }
    if let Some(f) = node.as_field_read() {
        return map_receiver_slot(&*f.read, slot, op, policy);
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
    if let Some(w) = node.as_wrap_one() {
        return bytes_receiver_slot(&*w.node, slot, op, policy);
    }
    // struct wrapper transparency (a value-form field write's BUFSET
    // receiver may arrive wrapped).
    if let Some(n) = node.as_typed() {
        return bytes_receiver_slot(&*n.node, slot, op, policy);
    }
    if let Some(f) = node.as_field_read() {
        return bytes_receiver_slot(&*f.read, slot, op, policy);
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
