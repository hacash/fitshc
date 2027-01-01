use super::expr::ParsedExpr;
use super::*;

impl Syntax {
    pub(super) fn parse_item(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Option<Box<FitIR>>> {
        Ok(self
            .parse_item_with_literal_kind(policy)?
            .map(|expr| expr.node))
    }

    /// DEF-h11-1: the recursion budget of the recursive-descent parser.
    /// Every syntactic nesting level enters through here (statement blocks,
    /// `(..)` groups, index keys, container elements, assign RHS); past
    /// `MAX_PARSE_DEPTH` the parse answers a located, directed error instead
    /// of overflowing the stack (SIGABRT — an uncatchable abort).
    pub(super) fn parse_item_with_literal_kind(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Option<ParsedExpr>> {
        self.mode.parse_depth += 1;
        if self.mode.parse_depth > MAX_PARSE_DEPTH {
            self.mode.parse_depth -= 1;
            return Err(self.err_here(format!(
                "source nests deeper than the parser depth cap of {MAX_PARSE_DEPTH} levels \
                 (parentheses, index chains, containers, nested blocks and chained \
                 assignments all count) — flatten it, e.g. bind intermediate values \
                 to locals"
            )));
        }
        let res = self.parse_item_nested(policy);
        self.mode.parse_depth -= 1;
        res
    }

    /// Lower the argument-free `revert` statement exactly like `return true`.
    /// Return guards and inline exits are shared with ordinary returns.
    pub(super) fn parse_return_value(
        &mut self,
        policy: &chain_policy::ChainPolicy,
        revert: bool,
    ) -> Ret<Box<FitIR>> {
        if revert {
            Ok(push_inst(Bytecode::PTRUE))
        } else {
            self.parse_required_item(policy)
        }
    }

    fn parse_item_nested(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Option<ParsedExpr>> {
        if self.cursor.at_end() {
            return Ok(None);
        }
        let item = match self.cursor.peek() {
            Some(Token::Keyword(KwTy::Const)) => {
                self.cursor.next()?;
                self.parse_const_stmt(policy)?;
                return Ok(None);
            }
            Some(Token::Keyword(KwTy::Var)) => {
                self.cursor.next()?;
                return self
                    .parse_local_stmt(SlotKind::Var, policy)
                    .map(|n| n.map(ParsedExpr::from_node));
            }
            Some(Token::Keyword(KwTy::Let)) => {
                self.cursor.next()?;
                return self
                    .parse_local_stmt(SlotKind::Let, policy)
                    .map(|n| n.map(ParsedExpr::from_node));
            }
            Some(Token::Keyword(KwTy::Bind)) => {
                self.cursor.next()?;
                self.parse_bind_stmt(policy)?;
                return Ok(None);
            }
            Some(Token::Keyword(KwTy::Lib)) => {
                self.cursor.next()?;
                self.parse_lib_stmt(policy)?;
                return Ok(None);
            }
            Some(Token::Keyword(KwTy::Param)) => {
                self.cursor.next()?;
                self.parse_param_stmt()?
            }
            Some(Token::Keyword(KwTy::ByteCode)) => {
                self.cursor.next()?;
                self.parse_bytecode_stmt()?
            }
            Some(Token::Keyword(KwTy::Log)) => {
                self.cursor.next()?;
                self.parse_log_stmt(policy)?
            }
            Some(Token::Keyword(KwTy::Require)) => {
                self.cursor.next()?;
                self.parse_require_stmt(policy)?
            }
            Some(Token::Keyword(KwTy::Assert)) => self.parse_assert_stmt(policy)?,
            Some(Token::Keyword(KwTy::Throw)) => {
                self.cursor.next()?;
                self.parse_single_value_stmt(
                    Bytecode::ERR,
                    "throw arguments must be expressions with return values",
                    policy,
                )?
            }
            Some(Token::Keyword(KwTy::Return | KwTy::Revert)) => {
                let revert = matches!(self.cursor.next()?, Token::Keyword(KwTy::Revert));
                // Inside a spliced
                // body, `return` has no call frame.
                // - Value-position construction (an if-else expression
                //   branch, a block expression): the wrapped value becomes
                //   the block's/branch's value — a transparent marker the
                //   sequence parsers treat as a terminator (semantics,
                //   unchanged, byte-identical).
                // - Statement-position construction (any nesting depth:
                //   while body, statement-if branch, hand-written block):
                //   an early return lowered to a structured block exit. A bare
                //   `return` (void exit) is only valid there.
                // The splicer's own top level handles its tail `return`
                // before parse_item runs.
                if self.mode.in_splice {
                    let ctx = self
                        .splice_ctx
                        .clone()
                        .expect("in_splice implies splice_ctx");
                    if !self.mode.expect_retval {
                        // Bare `return` (void exit): the next token closes
                        // the block, no value follows.
                        let bare = !revert
                            && matches!(
                                self.cursor.peek(),
                                Some(Token::Partition('}' | ')' | ']'))
                                    | Some(Token::Keyword(KwTy::End))
                            );
                        let node = if bare {
                            None
                        } else {
                            let value = self.parse_return_value(policy, revert)?;
                            if !value.return_value() {
                                return fail!(
                                    "return arguments must be expressions with return values"
                                );
                            }
                            if let Some(expected) = self.splice_ret_container.clone() {
                                self.check_container_assign(
                                    &expected,
                                    value.as_ref(),
                                    "inline/unit function return",
                                    false,
                                )?;
                            }
                            Some(value)
                        };
                        ctx.borrow_mut().early_count += 1;
                        return Ok(Some(ParsedExpr::from_node(draft::boxed(
                            draft::IRNodeSpliceRet {
                                node,
                                ctx,
                                early: true,
                            },
                        ))));
                    }
                    let value = self.parse_return_value(policy, revert)?;
                    if !value.return_value() {
                        return fail!("return arguments must be expressions with return values");
                    }
                    if let Some(expected) = self.splice_ret_container.clone() {
                        self.check_container_assign(
                            &expected,
                            value.as_ref(),
                            "inline/unit function return",
                            false,
                        )?;
                    }
                    return Ok(Some(ParsedExpr::from_node(draft::boxed(
                        draft::IRNodeSpliceRet {
                            node: Some(value),
                            ctx,
                            early: false,
                        },
                    ))));
                }
                let value = self.parse_return_value(policy, revert)?;
                if !value.return_value() {
                    return fail!("return arguments must be expressions with return values");
                }
                // Framed exit guard: the declared return
                // struct validates every return path on demand — a source
                // already proven to be the struct costs zero instructions.
                let value = self.apply_fn_exit_guard(value)?;
                push_single(Bytecode::RET, value)
            }
            Some(Token::Keyword(KwTy::Abort)) => self.parse_abort_stmt()?,
            Some(Token::Keyword(KwTy::End)) => {
                // is this `end` the compiler-appended implicit
                // terminator? `compile_body_with_macros` always pushes the
                // synthesized `end` as the LAST token of the body stream, so
                // "final token" identifies it; a hand-written `end` always
                // has the synthesized one trailing it (and when the body
                // already terminates, the sequence parser skips the
                // synthesized token instead of reaching this arm). Explicit
                // `end` is a LISTED terminating path and never
                // errors here; the implicit one is a fall-through.
                let at_implicit_tail_end = self.cursor.at_final_token();
                self.cursor.next()?;
                // `end` is the frame-less natural terminator of the
                // splice's own top level (handled by the splicer); inside any
                // nested block it has no expressible meaning — reject with
                // the rewrite hint.
                if self.mode.in_splice {
                    return fail!(
                        "{}'end' inside a nested block of a spliced (unit-function) \
                         body is not supported: the splice has no call frame to \
                         terminate; rewrite the block as a value-position if-else \
                         expression",
                        self.pos_here()
                    );
                }
                // A declared-return function may not fall through to
                // the implicit `end` — the frame would exit with no value.
                // Every path must end in `return <value>`, a tail
                // `codecall`, `end`/`abort`/`throw`, or a fully-terminating
                // if/else (those keep `terminated` true upstream, so this
                // arm is exactly the fall-through case). A raw
                // `bytecode { .. }` body is exempt: its opcodes (including
                // the exit `RET`) are the author's own, so there is nothing
                // the compiler can call a fall-through. The `end` below is
                // still emitted for byte stability.
                if at_implicit_tail_end
                    && !self.last_stmt_raw_bytecode
                    && let Some(ret_l1) = self.structs.ret_l1.clone()
                {
                    return Err(self.err_here(format!(
                        "function declares a return type ('{}') but execution falls off \
                         the end of the body: the implicit trailing `end` returns no \
                         value — finish every fall-through path with \
                         `return <value>` (a tail `codecall`, `end`/`abort`/`throw`, \
                         or a fully-terminating if/else also terminates)",
                        expr::l1_desc(&ret_l1)
                    )));
                }
                push_inst(Bytecode::END)
            }
            Some(Token::Keyword(KwTy::Break)) => {
                self.cursor.next()?;
                if self.mode.expect_retval {
                    return fail!("break statement cannot be used as expression");
                }
                if self.mode.loop_depth == 0 {
                    return fail!("break can only be used inside while loop");
                }
                push_inst(Bytecode::IRBREAK)
            }
            Some(Token::Keyword(KwTy::Continue)) => {
                self.cursor.next()?;
                if self.mode.expect_retval {
                    return fail!("continue statement cannot be used as expression");
                }
                if self.mode.loop_depth == 0 {
                    return fail!("continue can only be used inside while loop");
                }
                push_inst(Bytecode::IRCONTINUE)
            }
            _ => return self.parse_expr_bp(0, policy).map(Some),
        };
        Ok(Some(ParsedExpr::from_node(item)))
    }

    pub(super) fn parse_param_stmt(&mut self) -> Ret<Box<FitIR>> {
        self.cursor.expect_partition('{', "param format invalid")?;
        let mut params = 0u8;
        let mut names = Vec::new();
        loop {
            self.cursor.skip_soft_separators();
            match self.cursor.next()? {
                Token::Partition('}') => break,
                // §7.3.1: a raw identifier binds its name text like a plain
                // identifier (`param { `type` }`).
                Token::Identifier(id) | Token::RawIdentifier(id) => {
                    if params == u8::MAX {
                        return fail!("param index overflow");
                    }
                    names.push(id.clone());
                    self.bind_slot(id, params, SlotKind::Param)?;
                    params += 1;
                }
                _ => return fail!("param format invalid"),
            }
        }
        if params == 0 {
            return fail!("at least one param required");
        }
        self.emit.source_map.register_param_names(names)?;
        self.emit.source_map.register_param_prelude_count(params)?;
        Self::build_param_prelude(params as usize, false)
    }

    fn parse_local_stmt(
        &mut self,
        kind: SlotKind,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Option<Box<FitIR>>> {
        let label = maybe!(matches!(kind, SlotKind::Let), "let", "var");
        let name = self.expect_ident_name(&format!("{label} name"))?;
        let explicit_idx = match self.cursor.peek() {
            Some(Token::Identifier(alias)) => Self::parse_slot_alias(alias),
            _ => None,
        };
        if explicit_idx.is_some() {
            self.cursor.next()?;
        }
        // M3-pin × unified local type annotation:
        // scalars, value-form `Struct`, `ref <Struct>`, flat `list<T>` / `map<K, V>`,
        // and bare dynamic `list` / `map` / `tuple` (returned as `L1Ty::Dynamic`).
        let pinned_ty = if self.cursor.eat_keyword(KwTy::Colon) || self.cursor.eat_partition(':') {
            Some(self.parse_local_type_annotation()?)
        } else {
            None
        };
        let value = if self.cursor.eat_keyword(KwTy::Assign) {
            let expr = self.parse_required_item(policy)?;
            if !expr.return_value() {
                return fail!(
                    "{} initializer must be expressions with return values; do not use bind/var/let declarations directly",
                    label
                );
            }
            Some(expr)
        } else {
            None
        };
        match (explicit_idx, pinned_ty, value) {
            (idx, pinned, Some(value)) => self
                .bind_slot_with_value_pinned(name, idx, value, kind, pinned)
                .map(Some),
            (_, Some(pinned), None) => Err(self.err_here(format!(
                "annotated `{label}` declaration '{name}: {}' must have an initializer \
                 (`{label} {name}: {} = <expr>`)",
                expr::l1_desc(&pinned),
                expr::l1_desc(&pinned),
            ))),
            (Some(idx), None, None) => {
                self.bind_slot(name, idx, kind)?;
                // No PUT marks this declaration. The first write may be
                // later than the first read or confined to a nested branch.
                self.emit.source_map.suppress_slot(idx);
                Ok(None)
            }
            _ => fail!("{} statement format invalid", label),
        }
    }

    fn parse_bind_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Rerr {
        let name = self.expect_ident_name("bind name")?;
        self.cursor
            .expect_keyword(KwTy::Assign, "bind statement format invalid")?;
        let start = self.checkpoint();
        // Measure the temporary slots of this expression independently of
        // the frame peak reached by earlier, already closed blocks.
        self.local_max = self.local_alloc;
        let expr = self.parse_required_item(policy)?;
        expr.checkretval()?;
        let (cursor, symbols) = self.cursor.bind_body(start.cursor, &start.symbols);
        fn depends_on_context(node: &FitIR) -> bool {
            draft::read_type(node).is_some()
                || matches!(node, FitIR::IRLEAVE { .. })
                || node.as_splice_ret().is_some()
                || node.inputs().into_iter().any(depends_on_context)
        }
        // A pure assignment may consume its named target without leaving
        // a GET in the tree. Preserve that binding and aliases of it too.
        let needs_expansion = self.local_max > start.local_alloc
            || symbols.values().any(|v| match v {
                SymbolEntry::Slot(_) => true,
                SymbolEntry::Bind(b) => matches!(&**b, BindExpr::Template { .. }),
                _ => false,
            })
            || depends_on_context(&expr);
        if !needs_expansion {
            self.local_max = start.local_max;
            return self.bind_macro(name, expr);
        }
        let libs = self.finish_template(start)?;
        self.register_bind_symbol(
            name,
            SymbolEntry::Bind(Rc::new(BindExpr::Template {
                cursor,
                symbols,
                libs,
            })),
        )
    }

    fn parse_const_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Rerr {
        let name = self.expect_ident_name("const name")?;
        let explicit_ty = if self.cursor.eat_keyword(KwTy::Colon) {
            let ty_token = self.cursor.next()?;
            let Some(ty) = crate::lang::parse_const_value_ty(&ty_token) else {
                return fail!("const statement type invalid");
            };
            Some(ty)
        } else {
            None
        };
        self.cursor
            .expect_keyword(KwTy::Assign, "const statement format invalid")?;
        let token = self.cursor.next()?;
        let literal = crate::lang::parse_const_literal(token, explicit_ty, policy)?;
        self.register_const_symbol(name.clone(), draft::from_fit(literal.node))?;
        self.emit.source_map.register_const(name, literal.display)?;
        Ok(())
    }

    /// plan §7.1 (M1 slot decontrol) — the function-body `lib` statement: it
    /// serves ONLY the standalone compile/decompile paths (no unit injection —
    /// a unit's projection comes from its own domain table, never a body-local
    /// line). Slot law is minimal: any u8 0..=255 may be hand-declared;
    /// conflicts are the existing duplicate-name / duplicate-slot checks in
    /// [`Syntax::bind_lib`]. The band conventions survive as language
    /// conventions, not compile-time law: slot 0 is the main-call signer slot
    /// (the explicit-address form `lib X = 0: <contract>` is the standalone
    /// P2SH lockbox link, whose adrlibs table starts at 0 and has no
    /// signer); the injected band 200..=255 is reserved for the harness /
    /// test-frontend declaration rows, 254/255 being the `test`/`main` pair.
    /// See the language documentation entries (reverse registration, slot-0
    /// signalling) for the full conventions.
    fn parse_lib_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Rerr {
        let name = self.expect_ident_name("lib name")?;
        self.cursor
            .expect_keyword(KwTy::Assign, "lib statement format invalid")?;
        let Token::Integer(idx) = self.cursor.next()? else {
            return fail!("lib statement format invalid");
        };
        if idx > u8::MAX as u128 {
            return fail!("lib statement link index overflow");
        }
        let idx = idx as u8;
        let addr = if self.cursor.eat_keyword(KwTy::Colon) {
            let Token::Address(addr) = self.cursor.next()? else {
                return fail!("lib statement format invalid");
            };
            Some(addr as FieldAddress)
        } else {
            None
        };
        self.bind_lib(name, idx, addr, policy)?;
        Ok(())
    }

    fn parse_log_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        use Bytecode::*;
        let (open, close) = match self.cursor.peek() {
            Some(Token::Partition('(')) => ('(', ')'),
            Some(Token::Partition('{')) => ('{', '}'),
            Some(Token::Partition('[')) => ('[', ']'),
            _ => return fail!("log argv number invalid"),
        };
        let subs = self.parse_value_container(open, close, "log argv number invalid", policy)?;
        let inst = match subs.len() {
            2 => LOG1,
            3 => LOG2,
            4 => LOG3,
            5 => LOG4,
            _ => return fail!("log argv number invalid"),
        };
        super::call::build_log_irnode(inst, subs)
    }

    /// the source line of the statement keyword the cursor sits
    /// on, for the opt-in `assert_lines` rewrite. Fails loudly when the
    /// token carries no position: a `require` with a fabricated line would
    /// produce a silently wrong receipt.
    fn statement_span(&self) -> Ret<TokenSpan> {
        self.cursor.span().ok_or_else(|| {
            sys::err(
                "assert-lines: the statement has no source position, so it \
                 cannot be rewritten to `require <line>`",
            )
        })
    }

    /// Lower a test-root assertion to the same REQ as the token rewrite.
    /// Keep the source position through emission so an explicit require
    /// with the same numeric value cannot be mistaken for this assertion.
    fn parse_assert_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        let site = match self.assert_mode {
            AssertMode::Native => None,
            AssertMode::ContractLines => Some(self.statement_span()?),
            AssertMode::TestRoot => Some(self.cursor.current_span().ok_or_else(|| {
                sys::err("assert without a source position cannot be rewritten to `require <line>`")
            })?),
        };
        self.cursor.next()?;
        let expr = self.parse_required_item(policy)?;
        if !expr.return_value() {
            return fail!("assert arguments must be expressions with return values");
        }
        let Some(span) = site else {
            return Ok(push_single(Bytecode::AST, expr));
        };
        let req = IRNodeDouble {
            inst: Bytecode::REQ,
            subx: push_num(span.line as u128),
            suby: expr,
        };
        if self.assert_mode == AssertMode::TestRoot {
            Ok(draft::boxed(LocatedAssert {
                node: FitIR::boxed_from(req),
                span,
            }))
        } else {
            Ok(draft::boxed(req))
        }
    }

    /// `abort` — `ABT` by default; with the `assert_lines` switch
    /// on, `REQ <source line>, false` (an unconditional failure that names
    /// the source line in its receipt).
    fn parse_abort_stmt(&mut self) -> Ret<Box<FitIR>> {
        let line = if self.assert_mode == AssertMode::ContractLines {
            Some(self.statement_span()?.line)
        } else {
            None
        };
        self.cursor.next()?;
        Ok(match line {
            Some(line) => draft::boxed(IRNodeDouble {
                inst: Bytecode::REQ,
                subx: push_num(line as u128),
                suby: push_inst(Bytecode::PFALSE),
            }),
            None => push_inst(Bytecode::ABT),
        })
    }

    fn parse_single_value_stmt(
        &mut self,
        inst: Bytecode,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        let expr = self.parse_required_item(policy)?;
        if !expr.return_value() {
            return fail!("{}", err_msg);
        }
        Ok(push_single(inst, expr))
    }

    /// `require <errorValue>, <condition>` evaluates both values in source order.
    /// The VM requires a bounded non-Nil scalar error value on either branch.
    fn parse_require_stmt(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        let error_value = self.parse_required_item(policy)?;
        if !error_value.return_value() {
            return fail!("require error value must be an expression with a return value");
        }
        self.cursor
            .expect_partition(',', "require needs ',' between error value and condition")?;
        let cond = self.parse_required_item(policy)?;
        if !cond.return_value() {
            return fail!("require condition must be an expression with a return value");
        }
        if self.require_as_assert {
            // This operand contributes dependencies but no emitted region.
            self.emit.references.record_erased(&error_value);
            return Ok(push_single(Bytecode::AST, cond));
        }
        Ok(draft::boxed(IRNodeDouble {
            inst: Bytecode::REQ,
            subx: error_value,
            suby: cond,
        }))
    }

    fn parse_bytecode_stmt(&mut self) -> Ret<Box<FitIR>> {
        self.cursor
            .expect_partition('{', "bytecode format invalid")?;
        let mut parts = Vec::new();
        loop {
            match self.cursor.next()? {
                Token::Partition('}') => break,
                Token::Identifier(id) => parts.push(id),
                Token::Bytes(bytes) => parts.push(format!("0x{}", hex::encode(bytes))),
                Token::Integer(n) if n <= u8::MAX as u128 => parts.push(n.to_string()),
                _ => return fail!("bytecode format invalid"),
            }
        }
        let text = parts.join(" ");
        let codes = crate::rt::assemble_bytecode_raw(&text)?;
        let node = IRNodeBytecodes::new(codes).map_err(|e| sys::err(e.to_string()))?;
        Ok(draft::boxed(node))
    }
}
