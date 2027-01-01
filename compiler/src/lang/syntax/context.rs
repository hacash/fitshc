use super::*;
use hvm_address::VmPolicyExt as _;

#[derive(Clone, Copy)]
enum SequenceClose {
    TopLevel,
    Partition(char),
}

enum ResolvedSymbol {
    Slot { idx: u8, mutable: bool },
    Bind(Rc<BindExpr>),
    Expr(Box<FitIR>),
}

/// A pair of sibling IR subtrees (e.g. both arms of a ternary).
type IRNodePair = (Box<FitIR>, Box<FitIR>);

impl Syntax {
    pub(super) fn with_expect_retval<R>(
        &mut self,
        expect: bool,
        f: impl FnOnce(&mut Self) -> Ret<R>,
    ) -> Ret<R> {
        let prev = self.mode.expect_retval;
        self.mode.expect_retval = expect;
        let res = f(self);
        self.mode.expect_retval = prev;
        res
    }

    pub(super) fn with_ternary_true_branch<R>(
        &mut self,
        enabled: bool,
        f: impl FnOnce(&mut Self) -> Ret<R>,
    ) -> Ret<R> {
        let prev = self.mode.ternary_true_branch;
        self.mode.ternary_true_branch = enabled;
        let res = f(self);
        self.mode.ternary_true_branch = prev;
        res
    }

    pub(super) fn with_loop_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> Ret<R>) -> Ret<R> {
        self.mode.loop_depth += 1;
        let res = f(self);
        self.mode.loop_depth -= 1;
        res
    }

    pub(super) fn build_irlist(subs: Vec<Box<FitIR>>) -> Ret<IRNodeArray> {
        IRNodeArray::from_vec(subs, Bytecode::IRLISTR)
    }

    pub(super) fn build_list_node(&mut self, mut subs: Vec<Box<FitIR>>) -> Ret<Box<FitIR>> {
        use Bytecode::*;
        let len = subs.len();
        if len == 0 {
            return Ok(push_inst(NEWLIST));
        }
        subs.push(push_num(len as u128));
        subs.push(push_inst(PACKLIST));
        Ok(draft::boxed(Self::build_irlist(subs)?))
    }

    pub(super) fn build_param_prelude(params: usize, allow_zero: bool) -> Ret<Box<FitIR>> {
        use Bytecode::*;
        match params {
            0 if allow_zero => Ok(push_inst(POP)),
            1 => Ok(push_single_p1(PUT, 0, push_inst(ROLL0))),
            2.. => Ok(push_double(UNPACK, ROLL0, P0)),
            _ => fail!("at least one param required"),
        }
    }

    /// identifier-position consumption for the statement grammar:
    /// the NAME TEXT of the next token when it is an `Identifier` or a
    /// `RawIdentifier` (backticks stripped). A bare keyword answers the K8
    /// diagnostic with the backtick escape spelling; any other token a
    /// plain shape error.
    pub(super) fn expect_ident_name(&mut self, what: &str) -> Ret<String> {
        let token = self.cursor.next()?;
        match token.ident_text() {
            Some(text) => Ok(text.to_string()),
            None => Err(self.err_here(match &token {
                Token::Keyword(_) => {
                    let kw = crate::lang::token_desc(&token);
                    let kw = kw.trim_matches('\'');
                    format!(
                        "expected {what} but got the reserved keyword '{kw}' — keywords \
                         cannot be used as names unescaped; write the name as `{kw}` \
                         (backtick raw identifier) or rename it"
                    )
                }
                _ => format!("{what} format invalid"),
            })),
        }
    }

    pub(super) fn parse_slot_alias(name: &str) -> Option<u8> {
        if !start_with_char(name, '$') {
            return None;
        }
        name.trim_start_matches('$').parse::<u8>().ok()
    }

    pub(super) fn bind_slot(&mut self, name: String, idx: u8, kind: SlotKind) -> Rerr {
        self.reserve_slot(idx)?;
        if idx >= self.local_alloc {
            if idx == u8::MAX {
                return Err(self.err_here(format!("slot {idx} exceeds limit (max slot index 254)")));
            }
            self.local_alloc = idx + 1;
        }
        // the frame size (ALLOC para) tracks the high-water mark of
        // the cursor, never rolls back — see `finalize_alloc`.
        if self.local_alloc > self.local_max {
            self.local_max = self.local_alloc;
        }
        self.name_reserved_slot(name, idx, kind)
    }

    /// Attach a source name only after the allocation is visible. Inline
    /// arguments have already reserved their slots in the caller.
    pub(super) fn name_reserved_slot(&mut self, name: String, idx: u8, kind: SlotKind) -> Rerr {
        debug_assert!(self.slot_used.contains(&idx) && idx < self.local_alloc);
        let slot = Rc::new(SlotState {
            idx,
            mutable: !matches!(kind, SlotKind::Let),
        });
        self.register_bind_symbol(name.clone(), SymbolEntry::Slot(slot.clone()))?;
        self.slots.insert(idx, slot);
        self.emit.source_map.register_slot(idx, name.clone())?;
        // record the binding in the innermost open block scope so the
        // block exit rolls it back (index freed, name out of scope). Only
        // successful registrations are recorded; binds at body top level
        // (no open scope) never roll back.
        if let Some(scope) = self.scopes.last_mut() {
            scope.bound.push((name, idx));
        }
        Ok(())
    }

    pub(super) fn bind_slot_with_value_pinned(
        &mut self,
        name: String,
        idx: Option<u8>,
        mut value: Box<FitIR>,
        kind: SlotKind,
        pinned: Option<crate::ir::L1Ty>,
    ) -> Ret<Box<FitIR>> {
        // Compute RHS L1 type before binding the new slot (zero-byte check).
        let rhs_l1 = self.l1_of(value.as_ref());
        if let Some(ref target) = pinned {
            let label = maybe!(matches!(kind, SlotKind::Let), "let", "var");
            let site = format!("`{label} {name}: {}`", expr::l1_desc(target));
            if target.is_container() {
                // exact container
                // check (element/key literal checking, empty-container typing,
                // no covariance, reject Dynamic/Unknown sources), zero bytes.
                self.check_container_assign(target, value.as_ref(), &site, false)?;
            } else if target.is_known() {
                self.check_pinned_exact(&site, target, &rhs_l1)?;
            }
        }
        // `var $n = value` (decompiled, no sourcemap) has no second `$n`
        // token; the name itself is the slot alias and must bind that index
        // rather than `local_alloc`.
        let idx = idx
            .or_else(|| Self::parse_slot_alias(&name))
            .unwrap_or(self.local_alloc);
        self.bind_slot(name, idx, kind)?;
        // L2 pinned contract: pure compile-time zero-byte lock.
        // Bare dynamic container annotations (`var x: list = ..` / `map` /
        // `tuple`, represented as `L1Ty::Dynamic`) stay unpinned & Dynamic.
        if let Some(target) = pinned {
            if target.is_known() {
                // A raw container literal has no element schema of its own.
                // Preserve the declared shape for a later source replay,
                // without turning this into an explicit decoding cast.
                if target.is_container() || matches!(target, L1Ty::Struct(_) | L1Ty::RefStruct(_)) {
                    value = draft::boxed(Convert::local(value, target.clone()));
                }
                self.set_slot_pinned(idx, target.clone());
                self.set_slot_ty(idx, target);
            } else {
                self.set_slot_ty(idx, crate::ir::L1Ty::Dynamic);
            }
        } else if !matches!(rhs_l1, crate::ir::L1Ty::Unknown) {
            // M2/M3 L1 sideband: an initializer's known type
            // becomes the unannotated slot's `known`.
            self.set_slot_ty(idx, rhs_l1);
        }
        Ok(push_single_p1(Bytecode::PUT, idx, value))
    }

    /// Plan §3.2/D3 exact `≡` check for L2 pinned local initialization and
    /// assignment: RHS must be statically known and match `target` exactly
    /// (width, nominal struct identity, value vs ref form); Dynamic/Unknown is
    /// a compile error. Never emits any bytecode.
    fn check_pinned_exact(
        &self,
        site: &str,
        target: &crate::ir::L1Ty,
        rhs: &crate::ir::L1Ty,
    ) -> Rerr {
        let relation = rhs.relation_to(target);
        if relation == TypeRelation::Exact {
            return Ok(());
        }
        let target_desc = expr::l1_desc(target);
        let rhs_desc = expr::l1_desc(rhs);
        let hint = match target {
            crate::ir::L1Ty::Scalar(t) if t.is_uint() => format!(
                "write the literal in the target width (e.g. `1{}`) or cast explicitly with `as {}`",
                expr::width_hint(target),
                target_desc
            ),
            _ => format!("convert explicitly with `as {}`", target_desc),
        };
        if relation == TypeRelation::Unresolved {
            return Err(self.err_here(format!(
                "{site} requires an exact type match: expected '{target_desc}', \
                 got {rhs_desc} value; hint: {hint}"
            )));
        }
        let form_note = match (target, rhs) {
            (crate::ir::L1Ty::Struct(_), crate::ir::L1Ty::RefStruct(_))
            | (crate::ir::L1Ty::RefStruct(_), crate::ir::L1Ty::Struct(_)) => {
                " (value and reference struct forms are distinct)"
            }
            _ => "",
        };
        Err(self.err_here(format!(
            "{site} requires an exact type match: expected '{target_desc}', \
             got '{rhs_desc}'{form_note}; hint: {hint}"
        )))
    }

    pub(super) fn register_bind_symbol(&mut self, name: String, entry: SymbolEntry) -> Rerr {
        if self.symbols.contains_key(&name) {
            return Err(self.err_here(format!(
                "symbol '{}' already bound; hint: rename the variable or drop the earlier binding",
                name
            )));
        }
        self.symbols.insert(name, entry);
        Ok(())
    }

    pub(super) fn register_const_symbol(&mut self, name: String, node: Box<FitIR>) -> Rerr {
        self.register_bind_symbol(name, SymbolEntry::Const(node))
    }

    pub(super) fn bind_macro(&mut self, name: String, node: Box<FitIR>) -> Rerr {
        self.register_bind_symbol(name, SymbolEntry::Bind(Rc::new(BindExpr::Closed(node))))
    }

    pub(super) fn reserve_slot(&mut self, idx: u8) -> Rerr {
        if self.slot_used.contains(&idx) {
            return fail!("slot {} already bound", idx);
        }
        self.slot_used.insert(idx);
        Ok(())
    }

    fn resolve_symbol(&mut self, name: &str) -> Ret<ResolvedSymbol> {
        // Physical $n names remain directly writable, including declarations
        // omitted by a decompiler with no source map.
        if let Some(idx) = Self::parse_slot_alias(name) {
            return Ok(ResolvedSymbol::Slot { idx, mutable: true });
        }
        match self.symbols.get(name) {
            Some(SymbolEntry::Slot(slot)) => {
                if !self
                    .slots
                    .get(&slot.idx)
                    .is_some_and(|live| Rc::ptr_eq(live, slot))
                {
                    return Err(
                        self.err_here(format!("bind refers to local '{name}' outside its scope"))
                    );
                }
                Ok(ResolvedSymbol::Slot {
                    idx: slot.idx,
                    mutable: slot.mutable,
                })
            }
            Some(SymbolEntry::Bind(binding)) => Ok(ResolvedSymbol::Bind(binding.clone())),
            Some(SymbolEntry::Const(node)) => {
                // Prevent folding a named value into a literal. Finalization
                // counts surviving uses, including every cloned bind expression.
                let name_arc = std::sync::Arc::from(name);
                Ok(ResolvedSymbol::Expr(draft::boxed(draft::IRNodeConstRef {
                    span: self.cursor.consumed_name_span(name),
                    node: node.clone(),
                    name: name_arc,
                })))
            }
            // A unit function in a value position is a
            // type-position error — functions have no value; call the name
            // (which splices) instead. Never falls through to anything else.
            Some(SymbolEntry::UnitFn(_)) => Err(self.err_here(format!(
                "not a value: '{name}' is a function of this unit; call it as {name}(..) \
                 (a bare-name call splices its body here)",
            ))),
            None => Err(self.err_here(format!("not found: {name}"))),
        }
    }

    pub(super) fn link_symbol(
        &mut self,
        name: &str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        match self.resolve_symbol(name)? {
            ResolvedSymbol::Slot { idx, .. } => Ok(draft::with_read_type(
                push_local_get(idx, name.to_string()),
                self.slot_ty(idx),
            )),
            ResolvedSymbol::Expr(node) => Ok(node),
            ResolvedSymbol::Bind(binding) => match &*binding {
                BindExpr::Closed(node) => Ok(node.clone()),
                BindExpr::Template {
                    cursor,
                    symbols,
                    libs,
                } => {
                    // Lexical names belong to the definition. Temporary slots,
                    // operand types and exit context belong to this occurrence.
                    let caller = std::mem::replace(&mut self.cursor, cursor.clone());
                    let outer = std::mem::replace(&mut self.symbols, symbols.clone());
                    let outer_libs = std::mem::replace(&mut self.libs, libs.clone());
                    let result = self.with_cond_block_ctx(false, |s| {
                        s.with_ternary_true_branch(false, |s| s.parse_required_item(policy))
                    });
                    self.symbols = outer;
                    self.cursor = caller;
                    self.libs = outer_libs;
                    result
                }
            },
        }
    }

    fn resolve_lvalue_slot(&mut self, name: &str) -> Ret<(u8, bool)> {
        match self.resolve_symbol(name)? {
            ResolvedSymbol::Slot { idx, mutable } => Ok((idx, mutable)),
            ResolvedSymbol::Expr(_) | ResolvedSymbol::Bind(_) => {
                fail!("cannot assign to non-slot symbol '{}'", name)
            }
        }
    }

    pub(super) fn save_local(&mut self, name: &str, value: Box<FitIR>) -> Ret<Box<FitIR>> {
        let (idx, mutable) = self.resolve_lvalue_slot(name)?;
        if !mutable {
            return Err(self.err_here(format!(
                "cannot assign to immutable symbol '{}'; hint: declare it with `var` to make it mutable",
                name
            )));
        }
        let l1 = self.l1_of(value.as_ref());
        if let Some(pinned) = self.slot_pinned(idx) {
            // Plan §3.2/D3 + §3.6/D9: re-assigning a pinned local requires
            // exact `S ≡ T` (containers use `check_container_assign` so empty/
            // non-empty literals and no-covariance rules apply uniformly; zero bytes).
            let site = format!("assignment to `{name}: {}`", expr::l1_desc(&pinned));
            if pinned.is_container() {
                self.check_container_assign(&pinned, value.as_ref(), &site, false)?;
            } else {
                self.check_pinned_exact(&site, &pinned, &l1)?;
            }
        } else {
            // Plan §3.2: unannotated locals allow heterogeneous re-assignment
            // in straight-line flow; unconditionally update `known` (so an
            // unknown/dynamic RHS clears any stale prior type).
            self.set_slot_ty(idx, l1);
        }
        self.emit.source_map.mark_slot_mutated(idx);
        Ok(push_single_p1(Bytecode::PUT, idx, value))
    }

    pub(super) fn compound_op(op: Token) -> Ret<LxOp> {
        match op {
            Token::Keyword(KwTy::AsgAdd) => Ok(LxOp::Add),
            Token::Keyword(KwTy::AsgSub) => Ok(LxOp::Sub),
            Token::Keyword(KwTy::AsgMul) => Ok(LxOp::Mul),
            Token::Keyword(KwTy::AsgDiv) => Ok(LxOp::Div),
            _ => fail!("assign statement format invalid"),
        }
    }

    pub(super) fn assign_local(
        &mut self,
        name: &str,
        value: Box<FitIR>,
        op: Token,
    ) -> Ret<Box<FitIR>> {
        use vmwire::rt::uint;
        let (idx, mutable) = self.resolve_lvalue_slot(name)?;
        if !mutable {
            return Err(self.err_here(format!(
                "cannot assign to immutable symbol '{}'; hint: declare it with `var` to make it mutable",
                name
            )));
        }
        let op = Self::compound_op(op)?;
        let op_sym = op.symbol().trim_end_matches('=');
        let value_l1 = self.l1_of(value.as_ref());
        if let Some(pinned) = self.slot_pinned(idx) {
            // Plan §3.2/D3/D4: compound assignment `x op= v` on a pinned local
            // computes R = op(T, S_v) and requires `R ≡ T` (zero bytes).
            let Some(a) = pinned.scalar().filter(|t| t.is_uint()) else {
                return Err(self.err_here(format!(
                    "compound assignment `{name} {op_sym}= ..` needs a uint target: \
                     '{name}' is pinned as '{}', which does not support arithmetic",
                    expr::l1_desc(&pinned)
                )));
            };
            if !value_l1.is_known() {
                return Err(self.err_here(format!(
                    "compound assignment `{name} {op_sym}= ..` on pinned '{}' cannot verify exact \
                     result width from {} right-hand side; hint: cast explicitly \
                     with `as {}`",
                    a.name(),
                    expr::l1_desc(&value_l1),
                    a.name()
                )));
            }
            let Some(b) = value_l1.scalar().filter(|t| t.is_uint()) else {
                return Err(self.err_here(format!(
                    "compound assignment `{name} {op_sym}= ..` requires a uint right-hand side: cannot apply '{op_sym}=' to '{}' and '{}'",
                    a.name(),
                    expr::l1_desc(&value_l1)
                )));
            };
            let r_ty = uint::common_type(a, b).expect("checked uint operands");
            if r_ty != a {
                return Err(self.err_here(format!(
                    "compound assignment to `{name}: {}` must keep its exact pinned width: {} {op_sym}= {} widens to '{}', which is not '{}'; hint: write \
                     the right-hand side in '{}' width (e.g. `1{}`) or cast with `as {}`",
                    a.name(),
                    a.name(),
                    b.name(),
                    r_ty.name(),
                    a.name(),
                    a.name(),
                    expr::width_hint(&pinned),
                    a.name()
                )));
            }
        } else {
            // M2/M3 L1 sideband for unannotated locals: `x += v` produces
            // `max(W1, W2)` for uints; if RHS is not known, runtime
            // widening may occur so degrade `known` to Dynamic.
            let cur = self.slot_ty(idx);
            if let Some(a) = cur.scalar().filter(|t| t.is_uint()) {
                if let Some(wider) = value_l1.scalar().and_then(|b| uint::common_type(a, b)) {
                    self.set_slot_ty(idx, crate::ir::L1Ty::Scalar(wider));
                } else {
                    self.set_slot_ty(idx, crate::ir::L1Ty::Dynamic);
                }
            }
        }
        self.emit.source_map.mark_slot_mutated(idx);
        Ok(boxed(LocalUpdate {
            op,
            slot: idx,
            value,
        }))
    }

    pub(super) fn bind_lib(
        &mut self,
        name: String,
        idx: u8,
        addr: Option<FieldAddress>,
        policy: &chain_policy::ChainPolicy,
    ) -> Rerr {
        if self.libs.contains_key(&name) {
            return fail!("lib '{}' already bound", name);
        }
        if self.libs.values().any(|(bound, _)| *bound == idx) {
            return fail!("lib index {} binding already exists", idx);
        }
        if let Some(addr) = addr
            && !policy.is_contract(&addr)
        {
            return fail!(
                "lib address {} is not a contract address",
                addr.to_readable()
            );
        }
        self.libs.insert(name.clone(), (idx, addr));
        // Replaying a validated template reintroduces its library in the
        // captured environment. The function-wide map already contains it.
        if self
            .emit
            .source_map
            .lib(idx)
            .is_some_and(|l| l.name == name && l.address == addr)
        {
            return Ok(());
        }
        self.emit.source_map.register_lib(idx, name, addr)?;
        Ok(())
    }

    pub(super) fn link_lib(&self, name: &str) -> Ret<u8> {
        self.libs
            .get(name)
            .map(|v| v.0)
            .ok_or_else(|| sys::errf!("no lib binding '{}' found", name))
    }

    /// A closing delimiter belongs to this container. A mismatched one is
    /// an error here, before a nested parse can consume another token.
    fn sequence_done(&mut self, close: SequenceClose, err_msg: &'static str) -> Ret<bool> {
        self.cursor.skip_soft_separators();
        match close {
            SequenceClose::TopLevel => Ok(self.cursor.at_end()),
            SequenceClose::Partition(part) => match self.cursor.peek() {
                Some(Token::Partition(got)) if *got == part => {
                    self.cursor.next()?;
                    Ok(true)
                }
                Some(Token::Partition('}' | ')' | ']')) | None => fail!("{}", err_msg),
                Some(_) => Ok(false),
            },
        }
    }

    fn parse_sequence(
        &mut self,
        close: SequenceClose,
        keep_retval: bool,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Vec<Box<FitIR>>> {
        self.with_ternary_true_branch(false, |s| {
            s.with_expect_retval(keep_retval, |s| {
                let mut items = Vec::new();
                let mut terminated = false;
                while !s.sequence_done(close, err_msg)? {
                    if s.try_skip_redundant_terminal_end(terminated) {
                        continue;
                    }
                    if terminated {
                        return Err(s.err_here("unreachable code after terminal statement"));
                    }
                    let Some(item) = s.parse_item(policy)? else {
                        // A binding without an initializer emits no instruction.
                        s.last_stmt_raw_bytecode = false;
                        continue;
                    };
                    terminated = Exits::terminates(&item);
                    // C2/G7 follow-up: remember whether this item was a
                    // raw `bytecode { .. }` body. Such a body carries
                    // the author's own exit opcodes, so a declared-return
                    // function ending on it is not a fall-through (the
                    // appended `end` stays for byte stability).
                    s.last_stmt_raw_bytecode = item.as_bytecodes().is_some();
                    items.push(item);
                }
                if keep_retval {
                    match items.last() {
                        Some(last) if last.return_value() => {}
                        Some(_) => return Err(s.err_here("block expression must return a value")),
                        None => return Err(s.err_here("block expression cannot be empty")),
                    }
                }
                Ok(items)
            })
        })
    }

    pub(super) fn parse_top_level_items(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Vec<Box<FitIR>>> {
        self.parse_sequence(
            SequenceClose::TopLevel,
            false,
            "top-level format invalid",
            policy,
        )
    }

    pub(super) fn parse_value_container(
        &mut self,
        open: char,
        close: char,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Vec<Box<FitIR>>> {
        self.cursor.expect_partition(open, err_msg)?;
        self.parse_opened_value_container(close, err_msg, policy)
    }

    pub(super) fn parse_opened_value_container(
        &mut self,
        close: char,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Vec<Box<FitIR>>> {
        self.parse_opened_values(close, err_msg, policy, |_, _, _, arg| Ok(arg))
    }

    /// Consume each expression before parsing its successor. In an inline
    /// call the current result must survive all later argument evaluations.
    pub(super) fn parse_opened_values<T>(
        &mut self,
        close: char,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
        mut consume: impl FnMut(&mut Self, usize, usize, Box<FitIR>) -> Ret<T>,
    ) -> Ret<Vec<T>> {
        self.with_ternary_true_branch(false, |s| {
            s.with_expect_retval(true, |s| {
                let mut items = Vec::new();
                while !s.sequence_done(SequenceClose::Partition(close), err_msg)? {
                    let start = s.cursor.pos();
                    let item = s.parse_item_or_error(err_msg, policy)?;
                    item.checkretval()?;
                    items.push(consume(s, items.len(), start, item)?);
                }
                Ok(items)
            })
        })
    }

    pub(super) fn parse_key_value_container(
        &mut self,
        open: char,
        close: char,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Vec<IRNodePair>> {
        self.cursor.expect_partition(open, err_msg)?;
        self.with_ternary_true_branch(false, |s| {
            s.with_expect_retval(true, |s| {
                let mut pairs = Vec::new();
                while !s.sequence_done(SequenceClose::Partition(close), err_msg)? {
                    // A map key is an expression. The `:`
                    // after the key is this container's separator, never the
                    // library view-call separator, so the key parses with the
                    // ternary-true-branch flag: `map { k: v }` binds `k` as a
                    // value (a variable reference) instead of dispatching the
                    // selector call `k:v(..)`.
                    let key = s.with_ternary_true_branch(true, |s| {
                        s.parse_item_or_error(err_msg, policy)
                    })?;
                    key.checkretval()?;
                    s.cursor.expect_keyword(KwTy::Colon, err_msg)?;
                    let value = s.parse_item_or_error(err_msg, policy)?;
                    value.checkretval()?;
                    pairs.push((key, value));
                }
                Ok(pairs)
            })
        })
    }

    pub(super) fn parse_group_block(
        &mut self,
        keep_retval: bool,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<IRNodeArray> {
        let close = match self.cursor.next()? {
            Token::Partition('{') => '}',
            Token::Partition('(') => ')',
            Token::Partition('[') => ']',
            _ => return fail!("block format invalid"),
        };
        // A group block is a slot-allocation scope
        // — `{}` statement/value blocks, if branches and while bodies all
        // come through here; locals bound inside die at block exit and the
        // slot segment returns to the allocator for sibling reuse.
        self.with_block_scope(|s| {
            let subs = s.parse_sequence(
                SequenceClose::Partition(close),
                keep_retval,
                "block format invalid",
                policy,
            )?;
            s.join_leaves(&subs, false);
            IRNodeArray::from_vec(
                subs,
                maybe!(keep_retval, Bytecode::IRBLOCKR, Bytecode::IRBLOCK),
            )
        })
    }

    // Preserve the surrounding sequence's statement or expression mode.
    fn parse_item_or_error(
        &mut self,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        self.parse_item(policy)?
            .ok_or_else(|| sys::errf!("{}", err_msg))
    }

    pub(super) fn parse_required_item(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        self.with_expect_retval(true, |s| {
            s.parse_item_or_error("does not match next syntax node", policy)
        })
    }

    pub(super) fn try_skip_redundant_terminal_end(&mut self, terminated: bool) -> bool {
        if !terminated {
            return false;
        }
        self.cursor.eat_keyword(KwTy::End)
    }
}
