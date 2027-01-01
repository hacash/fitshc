//! compile-time splice of unit-scope functions.
//!
//! A bare-name call that resolves to a unit function (`function` of the
//! compilation unit or `function inline`) is spliced into the caller: the
//! arguments are evaluated in the caller's context and bound to fresh slots,
//! the callee's body tokens — hygienically renamed, carrying their own spans —
//! are parsed as a block expression right at the call site, and the result is
//! wrapped exactly like a hand-written `{ var p = a .. body }` block
//! (`IRBLOCKR` in expression position, `IRBLOCK` in statement position). The
//! compiled bytes of a spliced call are therefore byte-identical to the
//! hand-written monolithic body.
//!
//! A tail return contributes the value of the enclosing expression. An
//! earlier statement return is recorded until the body decides its result
//! convention. FitIR lowering selects a value exit, a temporary slot with
//! one final GET, or a void exit. All three use ordinary VmIR block exits.
//! Only the shared HVM backend owns jump offsets and label resolution.

use super::*;

/// Keep an argument in its final parameter slot before parsing the next
/// argument. Report arity errors before a per-argument type mismatch.
struct SpliceInput {
    slot: u8,
    value: Box<FitIR>,
    ty: Ret<L1Ty>,
}

/// The shared mode identifies the return destination of all early exits.
type SplicedBody = (
    Vec<Box<FitIR>>,
    std::rc::Rc<std::cell::RefCell<draft::SpliceExitCtx>>,
);

impl Syntax {
    /// Splice the unit function `idx` at this call site (the callee name is
    /// already resolved; `(...)` has not been consumed). See the module docs
    /// for the resulting instruction shape.
    pub(super) fn splice_unit_fn(
        &mut self,
        idx: usize,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        let span = self.cursor.consumed_name_span(&self.unit_fns[idx].name);
        if self.splicing.iter().any(|n| n == &self.unit_fns[idx].name) {
            let chain = self
                .splicing
                .iter()
                .map(|s| s.as_str())
                .collect::<Vec<_>>()
                .join(" -> ");
            return Err(self.err_here(format!(
                "recursive inline splice detected: {chain} -> {} (a unit function cannot \
                 call itself, directly or through other unit functions, by bare name)",
                self.unit_fns[idx].name
            )));
        }

        let params_len = self.unit_fns[idx].params.len();
        // This is the same scope as in { var p = expr ... body }. Each
        // argument sees the caller's names. An earlier parameter is live
        // while later expressions allocate their own blocks or inlines.
        let spliced: Ret<SplicedBody> = self.with_block_scope(|s| {
            let msg = "call argv format error";
            s.cursor.expect_partition('(', msg)?;
            let argvs = s.parse_opened_values(')', msg, policy, |s, i, start, value| {
                // Syntax errors have already used their own token positions.
                // Point a type mismatch at the supplied expression itself.
                let end = s.cursor.pos();
                s.cursor.set_pos(start);
                let ty = s.splice_argument_type(&s.unit_fns[idx], i, &value);
                s.cursor.set_pos(end);
                let slot = s.alloc_temp_slot()?;
                Ok(SpliceInput { slot, value, ty })
            })?;
            if argvs.len() != params_len {
                let name = s.unit_fns[idx].name.clone();
                return Err(s.err_here(format!(
                    "unit function '{name}' declares {params_len} parameter(s) but is called \
                     with {} argument(s)",
                    argvs.len()
                )));
            }

            // Hygiene: every binding the callee body introduces (params, var/let/
            // const/bind/lib declarations) is renamed to a fresh, deterministic
            // name; free names of the body keep resolving against the unit scope
            // only, so caller locals can never leak in.
            let (fn_name, fn_params, fn_tokens, fn_spans, fn_file) = {
                let f = &s.unit_fns[idx];
                (
                    f.name.clone(),
                    f.params.clone(),
                    f.tokens.clone(),
                    f.spans.clone(),
                    f.file.clone(),
                )
            };
            let binds = collect_bind_names(&fn_params, &fn_tokens);
            let mut rename: HashMap<String, String> = HashMap::new();
            // Names already taken anywhere visible (caller locals + unit scope +
            // names created by earlier splices): the fresh names must avoid them.
            let mut taken: HashSet<String> = s.symbols.keys().cloned().collect();
            taken.extend(s.unit_scope.keys().cloned());
            for orig in &binds {
                let fresh = fresh_name(&mut s.hygiene, &fn_name, orig, &mut taken);
                taken.insert(fresh.clone());
                rename.insert(orig.clone(), fresh);
            }
            let body_tokens = rename_tokens(&fn_tokens, &rename);
            let body_spans = fn_spans;

            // Splice state: unit-scope symbol view, callee body cursor + file.
            let saved_symbols = std::mem::replace(&mut s.symbols, s.unit_scope.clone());
            let saved_cursor =
                std::mem::replace(&mut s.cursor, Cursor::with_spans(body_tokens, body_spans));
            let saved_file = fn_file.or_else(|| s.source_file.clone());
            let saved_src_file = std::mem::replace(&mut s.source_file, saved_file);
            s.splicing.push(fn_name.clone());
            let was_in_splice = s.mode.in_splice;
            s.mode.in_splice = true;
            // fresh splice exit context for this block — statement-position
            // `return`s inside the body attach to it (degraded early returns).
            let splice_ctx =
                std::rc::Rc::new(std::cell::RefCell::new(draft::SpliceExitCtx::default()));
            let saved_splice_ctx = s.splice_ctx.replace(splice_ctx.clone());
            let splice_ret_l1 = s.unit_fns[idx]
                .ret_container
                .as_ref()
                .and_then(|c| c.resolve_l1(|n| s.struct_schema(n)));
            let saved_splice_ret = std::mem::replace(&mut s.splice_ret_container, splice_ret_l1);

            let result: Ret<Vec<Box<FitIR>>> = (|| {
                // Attach names only now, when the callee's environment is active.
                let mut subs: Vec<Box<FitIR>> = Vec::with_capacity(argvs.len() + 1);
                for ((pname, _), arg) in fn_params.iter().zip(argvs) {
                    let name = rename.get(pname).unwrap_or(pname).clone();
                    let ty = arg.ty?;
                    // The signature supplied the element type of a raw
                    // container. Keep it on the generated parameter PUT,
                    // since a replay has no access to this inline signature.
                    let value = if ty.is_container() && !s.l1_of(&arg.value).exact_eq(&ty) {
                        draft::boxed(Convert::local(arg.value, ty.clone()))
                    } else {
                        arg.value
                    };
                    s.name_reserved_slot(name, arg.slot, SlotKind::Var)?;
                    if !matches!(ty, L1Ty::Unknown) {
                        s.set_slot_ty(arg.slot, ty);
                    }
                    subs.push(push_single_p1(Bytecode::PUT, arg.slot, value));
                }
                let items = s.parse_spliced_body(policy)?;
                subs.extend(items);
                Ok(subs)
            })();

            // Restore the caller's parse state regardless of success.
            s.mode.in_splice = was_in_splice;
            s.splicing.pop();
            s.source_file = saved_src_file;
            s.cursor = saved_cursor;
            s.symbols = saved_symbols;
            s.splice_ctx = saved_splice_ctx;
            s.splice_ret_container = saved_splice_ret;

            let subs = result?;
            s.join_leaves(&subs, true);
            // Wrap like parse_group_block: keep the trailing value in expression
            // position, discard it in statement position.
            let keep = s.mode.expect_retval;
            // decide the early-return degradation mode
            // now that the whole body is parsed. No statement-position early
            // return -> PassThrough -> the emitted bytes are byte-identical to
            // the pre-splice (hard requirement).
            if splice_ctx.borrow().early_count > 0 {
                if !keep {
                    // Statement-position splice: void exit, no result slot.
                    splice_ctx.borrow_mut().mode = draft::SpliceRetMode::VoidExit;
                } else if subs.last().is_some_and(|l| Exits::returns_from_splice(l)) {
                    // Body terminates on every path: omit the tail GET; the early
                    // returns keep the value on the stack and jump to the block
                    // end (their trailing POP sits after the jump and is skipped).
                    splice_ctx.borrow_mut().mode = draft::SpliceRetMode::StackExit;
                } else {
                    // Branches write the result before a common tail GET.
                    // No first write can introduce a name visible to all uses.
                    let slot = s.alloc_temp_slot()?;
                    s.emit.source_map.suppress_slot(slot);
                    splice_ctx.borrow_mut().mode = draft::SpliceRetMode::SlotExit { slot };
                }
            }
            Ok((subs, splice_ctx))
        });

        let (subs, splice_ctx) = spliced?;
        // Wrap like parse_group_block: keep the trailing value in expression
        // position, discard it in statement position.
        let keep = self.mode.expect_retval;
        let inst = maybe!(keep, Bytecode::IRBLOCKR, Bytecode::IRBLOCK);
        let body = draft::boxed(draft::IRNodeSpliceBody {
            span,
            subs,
            inst,
            ctx: splice_ctx,
            name: self.unit_fns[idx].name.clone(),
        });
        // M2-core / L1 sideband (plan §3.4/splice track):
        // the callee's declared return struct or flat container types the
        // splice's value (pure compile-time sideband, zero bytes).
        if let Some(shape) = &self.unit_fns[idx].ret_struct
            && let Some(schema) = self.struct_schema(shape.name())
        {
            return Ok(draft::boxed(draft::Convert::new(body, shape.to_l1(schema))));
        }
        if let Some(cshape) = &self.unit_fns[idx].ret_container
            && let Some(ret_l1) = cshape.resolve_l1(|n| self.struct_schema(n))
        {
            return Ok(draft::boxed(draft::Convert::new(body, ret_l1)));
        }
        if let Some(vt) = self.unit_fns[idx].ret_ty
            && !matches!(vt, ValueTy::Compo | ValueTy::Tuple)
        {
            return Ok(draft::boxed(draft::Convert::new(
                body,
                crate::ir::L1Ty::Scalar(vt),
            )));
        }
        Ok(body)
    }

    /// Check each argument while the slot types still describe its own
    /// expression. A later argument can assign a different type to the
    /// same caller slot. The result is captured at the original read.
    fn splice_argument_type(&self, fun: &SpliceFn, i: usize, value: &FitIR) -> Ret<L1Ty> {
        let Some((pname, pty)) = fun.params.get(i) else {
            return Ok(L1Ty::Unknown); // diagnosed by the arity check
        };
        let fn_name = &fun.name;
        let actual = self.l1_of(value);
        if let Some(shape) = fun.param_structs.get(i).and_then(Option::as_ref) {
            let schema = self.struct_schema(shape.name()).ok_or_else(|| {
                self.err_here(format!(
                    "inline function '{fn_name}': parameter '{pname}' references unknown struct '{}'",
                    shape.name()
                ))
            })?;
            let expected = shape.to_l1(schema);
            if !actual.exact_eq(&expected) {
                return Err(self.err_here(format!(
                    "inline function '{fn_name}': parameter '{pname}' expects {}, got {} \
                     (splice struct parameters require exact nominal and form match)",
                    expr::l1_desc(&expected),
                    expr::l1_desc(&actual),
                )));
            }
            return Ok(expected);
        }
        if let Some(shape) = fun.param_containers.get(i).and_then(Option::as_ref) {
            let expected = shape.resolve_l1(|n| self.struct_schema(n)).ok_or_else(|| {
                self.err_here(format!(
                    "inline function '{fn_name}': parameter '{pname}' references unknown struct in `{}`",
                    shape.desc()
                ))
            })?;
            self.check_container_assign(
                &expected,
                value,
                &format!("inline function '{fn_name}': parameter '{pname}'"),
                false,
            )?;
            return Ok(expected);
        }
        if let Some(vt) = pty
            && !matches!(vt, ValueTy::Compo | ValueTy::Tuple)
            && !actual.exact_eq(&L1Ty::Scalar(*vt))
        {
            return Err(self.err_here(format!(
                "inline function '{fn_name}': parameter '{pname}' expects '{}', got '{}' \
                 (splice call requires exact type match; \
                 hint: use a typed literal like `1{}` or `as {}`)",
                vt.name(),
                expr::l1_desc(&actual),
                vt.name(),
                vt.name(),
            )));
        }
        Ok(actual)
    }

    /// Parse a spliced body's top-level statement sequence (splice
    /// semantics):
    /// - a tail `return e` becomes the sequence's trailing value `e`
    ///   (followed only by optional redundant `end`s — anything else is
    ///   unreachable code, same as the main language);
    /// - a tail `end` is the natural fall-through (dropped);
    /// - parse_item turns nested returns into inline exits and rejects
    ///   nested `end` statements;
    /// - other statements parse exactly like a block's statement sequence,
    ///   including the terminal-statement (unreachable code) rules.
    fn parse_spliced_body(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Vec<Box<FitIR>>> {
        let keep_retval = self.mode.expect_retval;
        self.with_expect_retval(keep_retval, |s| {
            let mut items: Vec<Box<FitIR>> = Vec::new();
            let mut terminated = false;
            loop {
                s.cursor.skip_soft_separators();
                if s.cursor.at_end() {
                    break;
                }
                match s.cursor.peek() {
                    Some(Token::Keyword(KwTy::Return | KwTy::Revert)) if !terminated => {
                        let revert = matches!(s.cursor.next()?, Token::Keyword(KwTy::Revert));
                        let value = s.parse_return_value(policy, revert)?;
                        if !value.return_value() {
                            return fail!(
                                "return arguments must be expressions with return values"
                            );
                        }
                        if let Some(expected) = s.splice_ret_container.clone() {
                            s.check_container_assign(
                                &expected,
                                value.as_ref(),
                                "inline/unit function return",
                                false,
                            )?;
                        }
                        items.push(value);
                        s.cursor.skip_soft_separators();
                        if matches!(s.cursor.peek(), Some(Token::Keyword(KwTy::End))) {
                            s.cursor.next()?;
                        }
                        if !s.cursor.at_end() {
                            return Err(s.err_here(
                                "unreachable code after 'return' in spliced function body",
                            ));
                        }
                        break;
                    }
                    Some(Token::Keyword(KwTy::End)) if !terminated => {
                        s.cursor.next()?;
                        s.cursor.skip_soft_separators();
                        while matches!(s.cursor.peek(), Some(Token::Keyword(KwTy::End))) {
                            s.cursor.next()?;
                        }
                        if !s.cursor.at_end() {
                            return Err(s.err_here(
                                "unreachable code after 'end' in spliced function body",
                            ));
                        }
                        break;
                    }
                    _ => {}
                }
                if s.try_skip_redundant_terminal_end(terminated) {
                    continue;
                }
                if terminated {
                    return Err(s.err_here("unreachable code after terminal statement"));
                }
                let Some(item) = s.parse_item(policy)? else {
                    continue;
                };
                terminated = Exits::terminates(&item);
                items.push(item);
            }
            if keep_retval {
                match items.last() {
                    Some(last) if last.return_value() => {}
                    Some(_) => {
                        return Err(s.err_here("block expression must return a value"));
                    }
                    None => {
                        return Err(s.err_here("block expression cannot be empty"));
                    }
                }
            }
            Ok(items)
        })
    }
}

/// Deterministic hygienic name: `__<fn>_<orig>_<n>` with a per-Syntax
/// counter. The counter never repeats, so two splices of the same function
/// in one body get distinct names; `taken` guards against a user name that
/// already spells like a generated one.
fn fresh_name(counter: &mut usize, fname: &str, orig: &str, taken: &mut HashSet<String>) -> String {
    loop {
        let n = *counter;
        *counter += 1;
        let cand = format!("__{}_{}_{}", fname, orig, n);
        if !taken.contains(&cand) {
            return cand;
        }
    }
}

/// Every binding name the callee body introduces: declared parameters plus
/// the names of `var`/`let`/`const`/`bind`/`lib` statements and `param { .. }`
/// blocks. `$`-prefixed names (macro params, explicit slot aliases) are left
/// alone — they are not hygiene-renamable.
fn collect_bind_names(
    params: &[(String, Option<ValueTy>)],
    tokens: &[Token],
) -> std::collections::BTreeSet<String> {
    let mut names: std::collections::BTreeSet<String> = params
        .iter()
        .map(|(n, _)| n.clone())
        .filter(|n| !start_with_char(n, '$'))
        .collect();
    let mut i = 0usize;
    while i < tokens.len() {
        match &tokens[i] {
            Token::Keyword(KwTy::Var | KwTy::Let | KwTy::Const | KwTy::Bind | KwTy::Lib) => {
                // §7.3.1: a raw identifier binding name is hygiene-renamed
                // like a plain one (the name TEXT is what binds).
                if let Some(n) = tokens.get(i + 1).and_then(|t| t.ident_text())
                    && !start_with_char(n, '$')
                {
                    names.insert(n.to_string());
                }
            }
            Token::Keyword(KwTy::Param) => {
                // `param { a b .. }` — collect the identifiers up to the
                // closing brace.
                let mut j = i + 1;
                if matches!(tokens.get(j), Some(Token::Partition('{'))) {
                    j += 1;
                    while let Some(t) = tokens.get(j) {
                        match t {
                            Token::Partition('}') => break,
                            Token::Identifier(n) | Token::RawIdentifier(n) => {
                                if !start_with_char(n, '$') {
                                    names.insert(n.clone());
                                }
                            }
                            _ => {}
                        }
                        j += 1;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    names
}

/// Apply the hygienic rename to the body tokens. Only renameable variable
/// references are rewritten ([`hygienic_keep_positions`] decides what stays);
/// §7.3.1: a raw identifier reference renames to the fresh plain name
/// (generated names are never keywords), while a kept raw token (selector or
/// field name) keeps its raw spelling.
fn rename_tokens(tokens: &[Token], map: &HashMap<String, String>) -> Vec<Token> {
    let keep = hygienic_keep_positions(tokens);
    tokens
        .iter()
        .enumerate()
        .map(|(i, t)| {
            let name = match t {
                Token::Identifier(n) | Token::RawIdentifier(n) => Some(n),
                _ => None,
            };
            match name {
                Some(n) if !keep.contains(&i) => match map.get(n) {
                    Some(m) => Token::Identifier(m.clone()),
                    None => t.clone(),
                },
                _ => t.clone(),
            }
        })
        .collect()
}

/// R5 hygiene (item 5): the identifier positions a hygienic rename
/// must NOT touch. A linear token scan classifies the language's
/// name-versus-reference grammar without a parse tree:
///
/// - selectors and field names directly after `.` (`Lib.fn(..)`, `q.x`) —
///   method/field names belong to their receiver's schema, not to the local
///   namespace;
/// - constructor and struct-declaration field names (`Point { x: e }`,
///   `struct P { x: u64 }`) — the identifier before the pair colon, directly
///   inside a brace a name opened (`{`/`,` at that brace's depth);
/// - identifiers in type positions: `as`/`is` targets, `-> T` return types,
///   `var/let/const x: T` annotation tails, parameter-list `name: T`
///   annotations, and `<...>` container type parameters inside a type tail
///   (kept by the type keywords and balanced angle brackets).
///
/// Everything else binds or references a variable and renames — map keys are
/// variable references, so `map { k: v }` renames `k` and `v` alike.
/// A kept `RawIdentifier` stays raw; a renamed one becomes the fresh plain
/// name. The scan is heuristic where the bare grammar is ambiguous
/// (`if x {` opens a brace a name preceded): the keep-side is deliberately
/// narrow — a missed field-name keep only breaks code that does not parse
/// today, while a wrongly kept variable reference would silently capture a
/// caller local.
pub(crate) fn hygienic_keep_positions(tokens: &[Token]) -> HashSet<usize> {
    use Token::Partition;

    #[derive(Clone, Copy, PartialEq)]
    enum Group {
        /// `(` / `[` — expression grouping; blocks constructor-field and
        /// annotation-colon classification from enclosing braces.
        Barrier,
        /// A block brace (`if c {`, `map { .. }`, plain `{ .. }`).
        BlockBrace,
        /// A brace an identifier opened: `Point { x: 1 }`.
        CtorBrace,
        /// A brace the `struct` keyword's name opened: `struct P { .. }`.
        /// Field colons here start declaration types, not field values.
        StructBrace,
        /// A parameter/argument list of a function-ish declaration
        /// (`function f(a: u64, b: ref Token)`, `define $m($x)`).
        ParamList,
    }

    let fn_modifier = |t: &Token| {
        matches!(
            t,
            Token::Keyword(
                KwTy::External
                    | KwTy::Inline
                    | KwTy::Debug
                    | KwTy::Release
                    | KwTy::Virtual
                    | KwTy::Abstract
                    | KwTy::Edit
                    | KwTy::View
                    | KwTy::Pure
                    | KwTy::Deploy
            )
        )
    };
    let fn_head = |t: &Token| {
        matches!(
            t,
            Token::Keyword(KwTy::Function | KwTy::Define | KwTy::Macro)
        )
    };
    // Keywords that continue a type tail (type heads and the `ref` prefix;
    // scalar type keywords keep `map<K, V>`-style lists classified).
    let type_keyword = |t: &Token| {
        matches!(
            t,
            Token::Keyword(
                KwTy::Ref
                    | KwTy::List
                    | KwTy::Map
                    | KwTy::Tuple
                    | KwTy::Bool
                    | KwTy::U8
                    | KwTy::U16
                    | KwTy::U32
                    | KwTy::U64
                    | KwTy::U128
                    | KwTy::Bytes
                    | KwTy::Address
            )
        )
    };

    let mut keep = HashSet::new();
    let mut groups: Vec<Group> = Vec::new();
    let mut decl_pending = false; // `var`/`let`/`const` seen; next identifier is the binding name
    let mut ann_colon = false; // that identifier seen; its colon starts the annotation type
    let mut type_tail: Option<usize> = None; // Some(angle depth)
    let mut prev_is_dot = false;

    for (i, t) in tokens.iter().enumerate() {
        let prev = if i > 0 { tokens.get(i - 1) } else { None };
        let next = tokens.get(i + 1);
        match t {
            Partition('(') => {
                // Param-list classification: `name(` whose name follows a
                // function-ish head (through modifier keywords).
                let is_param_list =
                    matches!(prev, Some(Token::Identifier(_) | Token::RawIdentifier(_))) && {
                        let mut j = i;
                        // step back over the name
                        j = j.saturating_sub(1);
                        // step back over modifier keywords
                        while j > 0 && fn_modifier(&tokens[j - 1]) {
                            j -= 1;
                        }
                        j > 0 && fn_head(&tokens[j - 1])
                    };
                groups.push(maybe!(is_param_list, Group::ParamList, Group::Barrier));
                type_tail = None;
                ann_colon = false;
            }
            Partition('[') => {
                groups.push(Group::Barrier);
                type_tail = None;
                ann_colon = false;
            }
            Partition('{') => {
                let kind = match prev {
                    Some(Token::Identifier(_) | Token::RawIdentifier(_)) => {
                        // `struct Name {` vs a constructor `Name {`.
                        let decl = i >= 2 && tokens[i - 2] == Token::Keyword(KwTy::Struct);
                        maybe!(decl, Group::StructBrace, Group::CtorBrace)
                    }
                    _ => Group::BlockBrace,
                };
                groups.push(kind);
                type_tail = None;
                ann_colon = false;
            }
            Partition(')' | ']' | '}') => {
                groups.pop();
                type_tail = None;
                ann_colon = false;
            }
            Token::Keyword(KwTy::As | KwTy::Is | KwTy::Arrow) => {
                type_tail = Some(0);
            }
            Token::Keyword(KwTy::Var | KwTy::Let | KwTy::Const) => {
                decl_pending = true;
                ann_colon = false;
                type_tail = None;
            }
            Token::Identifier(_) | Token::RawIdentifier(_) => {
                if prev_is_dot {
                    // Selector or field name after `.`.
                    keep.insert(i);
                } else if let Some(depth) = type_tail {
                    // A type name (struct name in `as T` / `: T` / `-> T` or
                    // inside `list<T>` / `map<K, V>`). Only close the tail at
                    // depth 0 so both `K` and `V` in `map<K, V>` stay kept.
                    keep.insert(i);
                    if depth == 0 {
                        type_tail = None;
                    }
                } else if decl_pending {
                    // The binding name itself renames; its colon (if any)
                    // starts the annotation type. (decl_pending is cleared
                    // for every identifier by the arm-final store below.)
                    ann_colon = true;
                } else if matches!(groups.last(), Some(Group::CtorBrace | Group::StructBrace))
                    && matches!(prev, Some(Partition('{') | Partition(',')))
                    && matches!(next, Some(Token::Keyword(KwTy::Colon)))
                {
                    // Constructor/declaration field name before the pair colon.
                    keep.insert(i);
                }
                decl_pending = false;
            }
            Partition(',') => {
                // Inside a type tail's `<...>` a comma separates type
                // parameters and the tail continues; anywhere else it ends it.
                match type_tail.as_ref() {
                    Some(depth) if *depth > 0 => {}
                    _ => type_tail = None,
                }
                ann_colon = false;
                decl_pending = false;
            }
            Token::Keyword(KwTy::Colon) => {
                if ann_colon
                    || (matches!(groups.last(), Some(Group::ParamList))
                        && matches!(
                            prev,
                            Some(Token::Identifier(_)) | Some(Token::RawIdentifier(_))
                        ))
                    || (matches!(groups.last(), Some(Group::StructBrace))
                        && matches!(
                            prev,
                            Some(Token::Identifier(_)) | Some(Token::RawIdentifier(_))
                        ))
                {
                    type_tail = Some(0);
                }
                ann_colon = false;
            }
            Token::Operator(OpTy::LT) => {
                if let Some(depth) = type_tail.as_mut() {
                    *depth += 1;
                }
            }
            Token::Operator(OpTy::GT) => match type_tail.as_mut() {
                Some(depth) if *depth > 1 => *depth -= 1,
                _ => type_tail = None,
            },
            Token::Operator(OpTy::BSHR) => match type_tail.as_mut() {
                Some(depth) if *depth > 2 => *depth -= 2,
                _ => type_tail = None,
            },
            other => {
                // Any other token ends an annotation/type context unless it
                // continues one (type keywords, `<` above).
                if !type_keyword(other) {
                    type_tail = None;
                }
                ann_colon = false;
                decl_pending = false;
            }
        }
        prev_is_dot = matches!(t, Token::Keyword(KwTy::Dot));
    }
    keep
}
