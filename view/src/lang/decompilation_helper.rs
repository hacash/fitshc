/// Encapsulates PrintOption-driven tweaks applied during decompilation.
pub struct DecompilationHelper<'a> {
    opt: &'a PrintOption<'a>,
}

enum SparseFrame<'a> {
    // Explicit slot indices suffice when the highest slot is declared.
    Indexed,
    // The frame extends past the last declaration.
    Reserved(&'a IRNodeParam1),
}

impl<'a> DecompilationHelper<'a> {
    pub fn new(opt: &'a PrintOption<'a>) -> Self {
        Self { opt }
    }

    pub fn block_prefix<X: IRExtension>(&self, arr: &IRNodeArray<X>) -> String {
        let _ = arr;
        // NOTE: lib prelude emission is handled explicitly at the formatter top-level (see `Formater::print`). Keeping this empty avoids injecting file-level declarations into nested/inline contexts.
        String::new()
    }

    pub fn should_trim_root_block<X: IRExtension>(&self, arr: &IRNodeArray<X>) -> bool {
        use Bytecode::*;
        // `tab == 0` alone is not "root": root statements also print at tab 0
        // (named channel), so a while/if body block would satisfy the same
        // predicate and lose its braces. The one-shot ticket admits exactly
        // one eligible block per root print session — the file-level root.
        self.opt.trim_root_block
            && self.opt.tab == 0
            && arr.inst == IRBLOCK
            && self.opt.take_root_trim_ticket()
    }

    pub fn prepare_root_block<X: IRExtension>(
        &self,
        arr: &IRNodeArray<X>,
    ) -> (usize, Option<String>) {
        use Bytecode::*;
        // Skip leading empty placeholders (they serialize to nothing but may exist in the IR array to reserve positions for later ALLOC injection).
        let mut first_real_idx: usize = 0;
        while first_real_idx < arr.subs.len() && arr.subs[first_real_idx].as_empty().is_some() {
            first_real_idx += 1;
        }

        // Locate alloc index if present (alloc could be at first_real_idx or first_real_idx+1 due to placeholder insertion patterns).
        let mut alloc_index: Option<usize> = None;
        for (i, s) in arr.subs.iter().enumerate().skip(first_real_idx).take(2) {
            if s.bytecode() == ALLOC as u8 {
                alloc_index = Some(i);
                break;
            }
        }

        if self.opt.trim_param_unpack {
            let param_idx = match alloc_index {
                Some(ai) => ai + 1,
                None => first_real_idx,
            };
            if let Some(line) = self.build_param_line(arr, param_idx) {
                if let Some(names) = self.infer_param_names(arr, param_idx) {
                    for i in 0..names.len() as u8 {
                        self.opt.mark_slot_put(i);
                    }
                }
                return (param_idx + 1, Some(line));
            }
            // No `param { ... }` rewrite for a canonical multi-param prelude
            // (`ALLOC(n)` + `UNPACK(ROLL0, P0)`): the alloc carries the slot
            // count, so trimming it would leave an orphan `unpack(...)` that
            // recompiles to different IR, and the unpack declares no names,
            // so the body must degrade to `$n`. Keep both prelude nodes and
            // suppress the covered slot names — the review channel's proven
            // byte-identical shape. (`n` counts every local slot: without a
            // sourcemap the true param count is not recoverable from the IR.)
            if let Some(ai) = alloc_index
                && let Some(count) = Self::canonical_unpack_prelude_slots(arr, ai)
            {
                for slot in 0..count {
                    self.opt.suppress_slot_name(slot);
                }
                return (ai, None);
            }
        }

        if self.opt.trim_head_alloc
            && let Some(ai) = alloc_index
        {
            return (ai + 1, None);
        }

        (first_real_idx, None)
    }

    /// A first PUT prints a declaration, and a recovered parameter prelude
    /// also binds slots. Neither GET nor an unused reservation binds a slot.
    fn sparse_frame<'n, X: PrintExtension>(
        &self,
        arr: &'n IRNodeArray<X>,
        start: usize,
    ) -> Option<SparseFrame<'n>> {
        fn collect<X: PrintExtension>(node: &IR<X>, slots: &mut [bool; 256]) -> bool {
            if X::REBUILDS_LOCALS && node.as_ext().is_some() {
                return true;
            }
            if let Some(put) = node.as_param1_single()
                && put.inst == Bytecode::PUT
            {
                slots[put.para as usize] = true;
            }
            let mut has_source_locals = false;
            node.for_each_child(|child| has_source_locals |= collect(child, slots));
            has_source_locals
        }

        let alloc = arr.subs[..start]
            .iter()
            .filter_map(|node| node.as_param1())
            .find(|param| param.inst == Bytecode::ALLOC)?;
        let count = alloc.para;
        let mut slots = [false; 256];
        // Merely lifting a VM tree into the compiler type does not introduce
        // implicit locals. Only actual source expressions may rebuild them.
        if arr.subs[start..]
            .iter()
            .any(|node| collect(node, &mut slots))
        {
            return None;
        }
        let mut frame = (count == 0).then_some(SparseFrame::Reserved(alloc));
        for slot in 0..count {
            if !slots[slot as usize] && !self.opt.slot_bound(slot) {
                frame = Some(if slot + 1 == count {
                    SparseFrame::Reserved(alloc)
                } else {
                    SparseFrame::Indexed
                });
                self.opt.suppress_slot_name(slot);
            }
        }
        frame
    }

    /// If the block contains a canonical param-unpack node at `start_idx`, return the
    /// corresponding `param { ... }` source line.
    pub fn try_build_param_line<X: IRExtension>(
        &self,
        arr: &IRNodeArray<X>,
        start_idx: usize,
    ) -> Option<String> {
        self.build_param_line(arr, start_idx)
    }

    fn matches_leaf<X: IRExtension>(node: &IR<X>, inst: Bytecode) -> bool {
        node.as_leaf().is_some_and(|leaf| leaf.inst == inst)
    }

    fn matches_param_prelude<X: IRExtension>(&self, node: &IR<X>, count: u8) -> bool {
        use Bytecode::*;
        match count {
            1 => node.as_param1_single().is_some_and(|single| {
                single.inst == PUT && single.para == 0 && Self::matches_leaf(&*single.subx, ROLL0)
            }),
            2.. => node.as_double().is_some_and(|double| {
                double.inst == UNPACK
                    && Self::matches_leaf(&*double.subx, ROLL0)
                    && Self::matches_leaf(&*double.suby, P0)
            }),
            _ => false,
        }
    }

    /// Slots covered by a canonical multi-param prelude whose `param { ... }`
    /// rewrite did not happen: `ALLOC(n)` immediately followed by
    /// `UNPACK(ROLL0, P0)`. `n` is the block's total slot count. None for any
    /// other shape — the single-param `PUT(slot 0, ROLL0)` form rebinds itself
    /// as `var $n = roll_0()` and needs no special handling.
    fn canonical_unpack_prelude_slots<X: IRExtension>(
        arr: &IRNodeArray<X>,
        alloc_index: usize,
    ) -> Option<u8> {
        use Bytecode::*;
        let alloc = arr.subs.get(alloc_index)?;
        if alloc.bytecode() != ALLOC as u8 {
            return None;
        }
        let count = alloc.as_param1()?.para;
        let unpack = arr.subs.get(alloc_index + 1)?;
        unpack
            .as_double()
            .is_some_and(|double| {
                double.inst == UNPACK
                    && Self::matches_leaf(&*double.subx, ROLL0)
                    && Self::matches_leaf(&*double.suby, P0)
            })
            .then_some(count)
    }

    /// Infer parameter names for a compiler-generated param prelude.
    /// Only SourceMap-backed param preludes are safe to rewrite as `param { ... }`.
    pub fn infer_param_names<X: IRExtension>(
        &self,
        arr: &IRNodeArray<X>,
        start_idx: usize,
    ) -> Option<Vec<String>> {
        if start_idx >= arr.subs.len() {
            return None;
        }
        let node = &arr.subs[start_idx];
        let map = self.opt.map?;
        let (Some(count), Some(names)) = (map.param_prelude_count(), map.param_names()) else {
            return None;
        };
        if names.len() != count as usize || !self.matches_param_prelude(&**node, count) {
            return None;
        }
        Some(names.clone())
    }

    fn build_param_line<X: IRExtension>(
        &self,
        arr: &IRNodeArray<X>,
        start_idx: usize,
    ) -> Option<String> {
        let names = self.infer_param_names(arr, start_idx)?;
        let indent = self.opt.indent.repeat(self.opt.tab);
        // keyword-named parameters render escaped (``param {
        // `type` }``) so the line is legal source again.
        let params = names
            .iter()
            .map(|n| crate::lang::escape_ident_name(n))
            .collect::<Vec<_>>()
            .join(", ");
        Some(format!("{}param {{ {} }}", indent, params))
    }

    pub fn should_flatten_syscall_cat(&self) -> bool {
        self.opt.flatten_syscall_cat
    }
}
