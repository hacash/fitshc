//! Rewind a speculative parse without leaking allocations, origins, or
//! inline exits into the actual body. Used by bind templates and loop joins.

use super::*;

pub(super) struct Checkpoint {
    pub(super) cursor: usize,
    pub(super) symbols: HashMap<String, SymbolEntry>,
    pub(super) local_alloc: u8,
    pub(super) local_max: u8,
    slots: HashMap<u8, Rc<SlotState>>,
    slot_used: HashSet<u8>,
    slot_tys: HashMap<u8, L1Ty>,
    slot_pinned: HashMap<u8, L1Ty>,
    scopes: Vec<ScopeMark>,
    libs: LibBindings,
    source_map: SourceMap,
    references: crate::ir::C9BodyRecord,
    warnings: usize,
    hygiene: usize,
    splice_early: Option<usize>,
    raw_bytecode: bool,
}

impl Syntax {
    pub(super) fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            cursor: self.cursor.pos(),
            symbols: self.symbols.clone(),
            local_alloc: self.local_alloc,
            local_max: self.local_max,
            slots: self.slots.clone(),
            slot_used: self.slot_used.clone(),
            slot_tys: self.slot_tys.clone(),
            slot_pinned: self.slot_pinned.clone(),
            scopes: self.scopes.clone(),
            libs: self.libs.clone(),
            source_map: self.emit.source_map.clone(),
            references: self.emit.references.clone(),
            warnings: self.emit.warnings.len(),
            hygiene: self.hygiene,
            splice_early: self.splice_ctx.as_ref().map(|c| c.borrow().early_count),
            raw_bytecode: self.last_stmt_raw_bytecode,
        }
    }

    pub(super) fn restore_checkpoint(&mut self, mark: &Checkpoint) {
        self.cursor.set_pos(mark.cursor);
        self.symbols.clone_from(&mark.symbols);
        self.local_alloc = mark.local_alloc;
        self.local_max = mark.local_max;
        self.slots.clone_from(&mark.slots);
        self.slot_used.clone_from(&mark.slot_used);
        self.slot_tys.clone_from(&mark.slot_tys);
        self.slot_pinned.clone_from(&mark.slot_pinned);
        self.scopes.clone_from(&mark.scopes);
        self.libs.clone_from(&mark.libs);
        self.emit.source_map.clone_from(&mark.source_map);
        self.emit.references.clone_from(&mark.references);
        self.emit.warnings.truncate(mark.warnings);
        self.hygiene = mark.hygiene;
        self.last_stmt_raw_bytecode = mark.raw_bytecode;
        if let (Some(ctx), Some(count)) = (&self.splice_ctx, mark.splice_early) {
            ctx.borrow_mut().early_count = count;
        }
    }

    /// Initial template validation still introduces function-scoped
    /// const/bind/lib declarations. Only execution effects are deferred.
    pub(super) fn finish_template(&mut self, mut mark: Checkpoint) -> Ret<LibBindings> {
        mark.cursor = self.cursor.pos();
        for (name, entry) in &self.symbols {
            if mark.symbols.contains_key(name) || matches!(entry, SymbolEntry::Slot(_)) {
                continue;
            }
            if let Some(value) = self.emit.source_map.get_const_value(name) {
                mark.source_map
                    .register_const(name.clone(), value.clone())?;
            }
            mark.symbols.insert(name.clone(), entry.clone());
        }
        let visible_libs = std::mem::replace(&mut mark.libs, self.libs.clone());
        for (name, &(idx, addr)) in &mark.libs {
            if !visible_libs.contains_key(name) {
                mark.source_map.register_lib(idx, name.clone(), addr)?;
            }
        }
        self.restore_checkpoint(&mark);
        Ok(visible_libs)
    }
}
