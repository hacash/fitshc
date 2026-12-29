// the constant-EXPRESSION evaluator for constant
// definition sites. `const NAME [: T] = <constexpr>` — the RHS may be an
// integer arithmetic / shift / bitwise expression over bare literals and
// EARLIER unit constants (their compile-time values substitute in), a `++`
// bytes chain (the test segment's derivation face, mirrored here), or a
// plain literal. Everything evaluates at compile time with the SAME fold
// math and width rules as function-body literal pairs (`Syntax::fold_uint_pair`).
//
// The grammar is deliberately closed: no comparisons (bool results are not
// part of the constant surface), no function calls, no operators beyond the
// fold set. The expression is self-delimiting — precedence climbing stops
// at any token that is neither a supported operator nor an operand, so the
// next declaration (`const` / `function` / `}` / …) terminates it naturally.

/// One evaluated constant expression: the IR face (`node`, the literal /
/// cast-chain shape the const table stores), the compile-time `value`
/// (what cross-constant references and override inference read), and the
/// source `display` for the source map.
pub struct ConstExprLiteral {
    pub node: Box<FitIR>,
    pub value: Value,
    pub display: String,
    /// True when the whole expression is ONE unsuffixed integer/character
    /// token — the spelling `inferred_const_override_ty` answers
    /// `UintCluster` for (the override then rides the whole uint cluster
    /// instead of a pinned width). Any operator, paren or const reference
    /// makes the result pinned to its produced width instead.
    pub bare_unsuffixed_int: bool,
    /// definition-dependency gate: the earlier consts this expression
    /// folded in by name (`const B = A + 1` records A; the `++` bytes chain
    /// records every named term). A recorded name gains a definition
    /// dependent, so a burn binding of it cannot reach the dependent — the
    /// slot gate refuses it and the wire falls back to a full recompile.
    pub def_dep_names: Vec<String>,
}

/// Evaluate a constant expression from `toks` (starting at offset 0).
/// Returns the literal and how many tokens were consumed. `mk_err` maps
/// `(token offset, message)` into the caller's error type (position-aware
/// for the top-level parser and the test-segment parser alike).
pub fn parse_const_expr<E>(
    toks: &[Token],
    consts: &[(String, Box<FitIR>)],
    mut mk_err: impl FnMut(usize, String) -> E,
    policy: &chain_policy::ChainPolicy,
) -> Result<(ConstExprLiteral, usize), E> {
    let mut p = ConstExprParser {
        toks,
        consts,
        mk_err: &mut mk_err,
        i: 0,
        deps: Vec::new(),
    };
    let term = p.parse_expr(0, policy)?;
    // A `++` never enters the fold path — after the first term, a CAT turns
    // the parse into the bytes-derivation chain (the test segment's face,
    // plan C8: "bytes concatenation keeps the test segment's existing ++
    // chain evaluation"). Integer operands
    // under `++` answer the chain's directed error.
    let literal = if matches!(p.peek(), Some(Token::Operator(OpTy::CAT))) {
        p.parse_bytes_chain(term, policy)?
    } else {
        term.into_literal()
    };
    let consumed = p.i;
    let mut literal = literal;
    literal.def_dep_names = std::mem::take(&mut p.deps);
    Ok((literal, consumed))
}

struct ConstExprTerm {
    node: Box<FitIR>,
    value: Value,
    display: String,
    bare_unsuffixed_int: bool,
    // Stays true through folds of untyped integers, unlike the override
    // flag above. A reference already has its stored width.
    untyped_uint: bool,
}

impl ConstExprTerm {
    fn into_literal(self) -> ConstExprLiteral {
        ConstExprLiteral {
            node: self.node,
            value: self.value,
            display: self.display,
            bare_unsuffixed_int: self.bare_unsuffixed_int,
            // Filled by `parse_const_expr` from the parser's dependency
            // list after the whole expression parses.
            def_dep_names: Vec::new(),
        }
    }
}

struct ConstExprParser<'a, E> {
    toks: &'a [Token],
    consts: &'a [(String, Box<FitIR>)],
    mk_err: &'a mut dyn FnMut(usize, String) -> E,
    i: usize,
    /// Names of the earlier consts folded into this expression by name
    /// (`const_term` pushes one entry per resolution, `++` chain included).
    deps: Vec<String>,
}

impl<'a, E> ConstExprParser<'a, E> {
    fn err(&mut self, off: usize, msg: impl std::fmt::Display) -> E {
        (self.mk_err)(off, msg.to_string())
    }

    fn peek(&self) -> Option<&Token> {
        self.toks.get(self.i)
    }

    /// Precedence climbing over the shared fold-op set; POW is
    /// right-associative (`next_min_prec` mirrors the body parser).
    fn parse_expr(
        &mut self,
        min_prec: u8,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<ConstExprTerm, E> {
        let mut left = self.parse_term(policy)?;
        loop {
            let Some(Token::Operator(op)) = self.peek() else {
                break;
            };
            let op = *op;
            if !matches!(
                op,
                OpTy::POW
                    | OpTy::MUL
                    | OpTy::DIV
                    | OpTy::MOD
                    | OpTy::ADD
                    | OpTy::SUB
                    | OpTy::BSHL
                    | OpTy::BSHR
                    | OpTy::BAND
                    | OpTy::BXOR
                    | OpTy::BOR
            ) || op.level() < min_prec
            {
                break;
            }
            self.i += 1;
            let right = self.parse_expr(op.next_min_prec(), policy)?;
            left = self.fold_terms(op, left, right, policy)?;
        }
        Ok(left)
    }

    fn parse_term(&mut self, policy: &chain_policy::ChainPolicy) -> Result<ConstExprTerm, E> {
        let off = self.i;
        let Some(token) = self.peek().cloned() else {
            return Err(self.err(off, "expected a constant expression but got EOF"));
        };
        self.i += 1;
        match token {
            Token::Partition('(') => {
                let term = self.parse_expr(0, policy)?;
                if !matches!(self.peek(), Some(Token::Partition(')'))) {
                    return Err(self.err(self.i, "expected ')' to close the const expression"));
                }
                self.i += 1;
                Ok(term)
            }
            Token::Integer(n) => {
                let node = push_num(n);
                let value = crate::lang::ir_literal_value(node.as_ref(), policy)
                    .expect("push_num always carries a literal value")
                    .expect("push_num always carries a literal value");
                Ok(ConstExprTerm {
                    node,
                    value,
                    display: n.to_string(),
                    bare_unsuffixed_int: true,
                    untyped_uint: true,
                })
            }
            Token::IntegerWithSuffix(n, kw) => {
                let Some(ty) = crate::lang::parse_const_value_ty(&Keyword(kw)) else {
                    return Err(self.err(off, "const literal type suffix invalid"));
                };
                let node = crate::lang::cast_const_node_same_cluster(push_num(n), ty, policy)
                    .map_err(|e| self.err(off, format!("{e}")))?;
                let value = crate::lang::ir_literal_value(node.as_ref(), policy)
                    .expect("a cast const node always carries a literal value")
                    .expect("a cast const node always carries a literal value");
                Ok(ConstExprTerm {
                    node,
                    value,
                    display: format!("{n}{ty}", ty = ty.name()),
                    bare_unsuffixed_int: false,
                    untyped_uint: false,
                })
            }
            Token::Character(b) => {
                let node = push_num(u128::from(b));
                let value = crate::lang::ir_literal_value(node.as_ref(), policy)
                    .expect("push_num always carries a literal value")
                    .expect("push_num always carries a literal value");
                Ok(ConstExprTerm {
                    node,
                    value,
                    display: format!("'{}'", b as char),
                    bare_unsuffixed_int: true,
                    untyped_uint: true,
                })
            }
            Token::Bytes(bytes) => {
                let node = push_bytes(&bytes).map_err(|e| self.err(off, format!("{e}")))?;
                let display = match String::from_utf8(bytes.clone()) {
                    Ok(text)
                        if !text.is_empty() && text.bytes().all(|c| (0x20..=0x7E).contains(&c)) =>
                    {
                        format!("\"{}\"", text.escape_default())
                    }
                    _ => format!("0x{}", hex::encode(&bytes)),
                };
                Ok(ConstExprTerm {
                    value: Value::Bytes(bytes),
                    node,
                    display,
                    bare_unsuffixed_int: false,
                    untyped_uint: false,
                })
            }
            Token::Address(addr) => Ok(ConstExprTerm {
                node: push_addr(addr),
                value: Value::Address(addr),
                display: addr.to_readable(),
                bare_unsuffixed_int: false,
                untyped_uint: false,
            }),
            Token::Keyword(KwTy::True) => Ok(ConstExprTerm {
                node: push_inst(Bytecode::PTRUE),
                value: Value::Bool(true),
                display: "true".to_string(),
                bare_unsuffixed_int: false,
                untyped_uint: false,
            }),
            Token::Keyword(KwTy::False) => Ok(ConstExprTerm {
                node: push_inst(Bytecode::PFALSE),
                value: Value::Bool(false),
                display: "false".to_string(),
                bare_unsuffixed_int: false,
                untyped_uint: false,
            }),
            Token::Identifier(id) | Token::RawIdentifier(id) => self.const_term(off, &id, policy),
            other => Err(self.err(
                off,
                format!(
                    "expected a constant expression (integer / bytes / bool / address \
                     literal, a declared const name, or + - * / % ** << >> & ^ | over \
                     integers), got {}",
                    crate::lang::token_desc(&other)
                ),
            )),
        }
    }

    /// A const NAME at a definition site substitutes the constant's
    /// compile-time value (plan C8 task 3 / note: in `const B = A + 1`
    /// the A + 1 is folded at compile time — definition-site references never become
    /// slots, so the burn binding of A does not reach B). C9: the folded-in
    /// name joins `deps` — the slot gate marks A non-burnable so a binding
    /// of A takes the full-recompile road, which refolds B.
    fn const_term(
        &mut self,
        off: usize,
        id: &str,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<ConstExprTerm, E> {
        let Some((_, node)) = self.consts.iter().find(|(n, _)| n == id) else {
            return Err(self.err(
                off,
                format!("unknown const '{id}' in a constant expression"),
            ));
        };
        self.deps.push(id.to_string());
        let node = node.clone();
        let value = match crate::lang::ir_literal_value(node.as_ref(), policy) {
            Ok(Some(value)) => value,
            Ok(None) => {
                return Err(self.err(
                    off,
                    format!("const '{id}' does not carry a compile-time value"),
                ));
            }
            Err(e) => return Err(self.err(off, format!("{e}"))),
        };
        Ok(ConstExprTerm {
            node,
            value,
            display: id.to_string(),
            bare_unsuffixed_int: false,
            untyped_uint: false,
        })
    }

    /// Use the same computation and placement as the function-body folder.
    /// Errors here are DEFINITION-site compile errors (the value must
    /// exist); the use-site warning face is the folder's separate law.
    fn fold_terms(
        &mut self,
        op: OpTy,
        left: ConstExprTerm,
        right: ConstExprTerm,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<ConstExprTerm, E> {
        let op_off = self.i.saturating_sub(1);
        if !left.value.ty().is_uint() || !right.value.ty().is_uint() {
            return Err(self.err(
                op_off,
                format!(
                    "operator '{}' in a constant expression expects integer operands, \
                     got '{}' and '{}'",
                    op.symbol(),
                    left.value.ty().name(),
                    right.value.ty().name()
                ),
            ));
        }
        let (Ok(a), Ok(b)) = (left.value.extract_u128(), right.value.extract_u128()) else {
            return Err(self.err(op_off, "constant expression operands must be integers"));
        };
        let node = Syntax::fold_uint_pair(op, &*left.node, &*right.node, a, b, left.untyped_uint)
            .map_err(|e| self.err(op_off, format!("{e}")))?;
        let value = match crate::lang::ir_literal_value(node.as_ref(), policy) {
            Ok(Some(value)) => value,
            Ok(None) => {
                return Err(self.err(op_off, "constant expression folded to a non-literal face"));
            }
            Err(e) => return Err(self.err(op_off, format!("{e}"))),
        };
        Ok(ConstExprTerm {
            display: format!("{} {} {}", left.display, op.symbol(), right.display),
            node,
            value,
            bare_unsuffixed_int: false,
            untyped_uint: left.untyped_uint
                && (right.untyped_uint || matches!(op, OpTy::BSHL | OpTy::BSHR)),
        })
    }

    /// The `++` bytes-derivation chain — the test segment's existing face
    /// (`const_bytes_operand` law): operands are bytes literals or earlier
    /// const names whose value is bytes. The chain evaluates to ONE
    /// `push_bytes` node (the const-hoisting shape).
    fn parse_bytes_chain(
        &mut self,
        first: ConstExprTerm,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<ConstExprLiteral, E> {
        let Value::Bytes(mut acc) = first.value else {
            return Err(self.err(
                self.i,
                format!(
                    "'++' in a constant expression expects bytes operands, got '{}'",
                    first.value.ty().name()
                ),
            ));
        };
        let mut display = first.display;
        while matches!(self.peek(), Some(Token::Operator(OpTy::CAT))) {
            self.i += 1;
            let off = self.i;
            let next = self.parse_term(policy)?;
            let Value::Bytes(part) = next.value else {
                return Err(self.err(
                    off,
                    format!(
                        "'++' in a constant expression expects bytes operands, got '{}'",
                        next.value.ty().name()
                    ),
                ));
            };
            acc.extend(part);
            display = format!("{display} ++ {}", next.display);
        }
        let node = push_bytes(&acc).map_err(|e| self.err(self.i, format!("{e}")))?;
        Ok(ConstExprLiteral {
            display,
            node,
            value: Value::Bytes(acc),
            bare_unsuffixed_int: false,
            def_dep_names: std::mem::take(&mut self.deps),
        })
    }
}
