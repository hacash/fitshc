use super::*;
use vmwire::rt::uint;

enum UintLiteralCombine {
    Folded(Box<FitIR>),
    Keep(Box<FitIR>, Box<FitIR>),
}

/// The IR for a suffixed literal can be identical to its unsuffixed
/// spelling. Preserve the distinction through folds and parentheses until
/// a shift can use it, without emitting a cast or changing the stored IR.
pub(super) struct ParsedExpr {
    pub(super) node: Box<FitIR>,
    untyped_uint: bool,
}

impl ParsedExpr {
    pub(super) fn from_node(node: Box<FitIR>) -> Self {
        Self {
            node,
            untyped_uint: false,
        }
    }
}

impl Syntax {
    pub(super) fn parse_expr_bp(
        &mut self,
        min_prec: u8,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<ParsedExpr> {
        let ParsedExpr {
            node: mut left,
            mut untyped_uint,
        } = self.parse_prefix_expr(policy)?;
        loop {
            if self.try_parse_postfix(&mut left, policy)? {
                untyped_uint = false;
                continue;
            }
            let Some(op) = self.peek_binary_operator() else {
                break;
            };
            if op.level() < min_prec {
                break;
            }
            self.cursor.next()?;
            let ParsedExpr {
                node: right,
                untyped_uint: right_untyped,
            } = self.parse_expr_bp(op.next_min_prec(), policy)?;
            left.checkretval()?;
            right.checkretval()?;
            // `0xff ++ p` on a struct operand is the closed
            // bytes base — compile-time rejection, explicit `p as bytes`.
            if op == OpTy::CAT {
                for side in [left.as_ref(), right.as_ref()] {
                    match self.l1_of(side) {
                        crate::ir::L1Ty::Struct(_) => {
                            return Err(self.err_here(
                                "a struct value has no `++` concat: the bytes base is closed — write `(p as bytes)` on the struct side",
                            ));
                        }
                        crate::ir::L1Ty::RefStruct(_) => {
                            return Err(self.err_here(
                                "a reference-form struct has no `++` concat: the base is closed — freeze first with `(q as bytes)`",
                            ));
                        }
                        _ => {}
                    }
                }
            }
            // cross-cluster scalar arithmetic/comparison is a
            // compile-time error at every guard level (zero bytes). `++`
            // (CAT) is its own byte-concatenation base and stays outside
            // this law; `&&`/`||` are logic, not scalar-domain operations.
            if !matches!(op, OpTy::CAT | OpTy::AND | OpTy::OR) {
                self.check_scalar_cluster_compat(op, left.as_ref(), right.as_ref())?;
            }
            match self.combine_uint_literals(op, left, right, untyped_uint, policy)? {
                UintLiteralCombine::Folded(node) => {
                    untyped_uint &= right_untyped || matches!(op, OpTy::BSHL | OpTy::BSHR);
                    left = node;
                }
                UintLiteralCombine::Keep(subx, suby) => {
                    untyped_uint = false;
                    left = crate::ir::boxed(IRNodeDouble {
                        hrtv: true,
                        inst: op.bytecode(),
                        subx,
                        suby,
                    });
                }
            }
        }
        if min_prec == 0 && self.cursor.eat_partition('?') {
            left.checkretval()?;
            let before = self.slot_tys.clone();
            let yes = self
                .with_ternary_true_branch(true, |s| s.parse_expr_bp(0, policy))?
                .node;
            yes.checkretval()?;
            let after_yes = self.slot_tys.clone();
            if !self.cursor.eat_keyword(KwTy::Colon) {
                return Err(self.err_here("ternary expression missing ':' after '?'"));
            }
            self.slot_tys = before;
            let no = self.parse_expr_bp(0, policy)?.node;
            no.checkretval()?;
            let after_no = self.slot_tys.clone();
            self.slot_tys = self.join_slot_tys(&after_yes, &after_no);
            untyped_uint = false;
            left = Self::build_choose_node(left, yes, no);
        }
        Ok(ParsedExpr {
            node: left,
            untyped_uint,
        })
    }

    fn build_choose_node(cond: Box<FitIR>, yes: Box<FitIR>, no: Box<FitIR>) -> Box<FitIR> {
        crate::ir::boxed(IRNodeTriple {
            hrtv: true,
            inst: Bytecode::CHOOSE,
            subx: cond,
            suby: yes,
            subz: no,
        })
    }

    /// cross-cluster scalar arithmetic and comparison are compile
    /// errors at every guard level and every function kind (zero bytes —
    /// the check runs at parse time on the L1 sideband). The clusters are
    /// the same-cluster conversion domains
    /// ([`ValueTy::can_cast_param_to`]): the uint family mixes freely
    /// (runtime range checks own narrowing); every other scalar matches
    /// only itself, plus the mutually-castable `Address ↔ Bytes` pair.
    ///
    /// - Arithmetic (`+ - * / % ** << >> & ^ |`): both operands must live
    ///   in the uint cluster when both are known — a uint mixed with a
    ///   known non-uint scalar (`u64 + bool`) is the G4 cross-cluster.
    ///   Two non-uint scalars of the SAME cluster (`bytes + bytes`) are
    ///   not a G4 cross-cluster; they stay a runtime matter.
    /// - Comparison (`== != < > <= >=`): both known scalars must be
    ///   same-cluster (`u64 == bytes` is the G4 cross-cluster).
    ///
    /// `++` never reaches here (its own closed-bytes base), and
    /// `&&`/`||`/`!` are logic — any value may act as a condition.
    /// Unknown/Dynamic/Opaque sources and non-scalar L1 shapes
    /// (containers, structs) skip the check: G4 is exactly "scalar vs
    /// scalar, provably different clusters".
    fn check_scalar_cluster_compat(&self, op: OpTy, left: &FitIR, right: &FitIR) -> Ret<()> {
        use OpTy::*;
        let arithmetic = matches!(
            op,
            ADD | SUB | MUL | DIV | MOD | POW | BSHL | BSHR | BAND | BXOR | BOR
        );
        let comparison = matches!(op, EQ | NEQ | LT | LE | GT | GE);
        if !(arithmetic || comparison) {
            return Ok(());
        }
        let (Some(a), Some(b)) = (self.l1_of(left).scalar(), self.l1_of(right).scalar()) else {
            return Ok(());
        };
        let ok = if arithmetic {
            // A uint mixed with a known non-uint scalar is the G4 defect.
            !((a.is_uint() && !b.is_uint()) || (!a.is_uint() && b.is_uint()))
        } else {
            a.can_cast_param_to(b)
        };
        if ok {
            return Ok(());
        }
        let hint = if arithmetic {
            "cast one side to the other's uint width or retype the value"
        } else {
            "cast one side explicitly (e.g. `as bytes` / `as u64`) or compare like with like"
        };
        Err(self.err_here(format!(
            "operator '{}' crosses scalar clusters: '{}' vs '{}' (cross-cluster \
             arithmetic and comparison are compile errors at every guard level; hint: {hint})",
            op.symbol(),
            a.name(),
            b.name(),
        )))
    }

    /// the constant-fold placement law for a computed
    /// literal result. `target` is the operands' joined (max) produced
    /// width.
    /// - Both operands untyped → WIDEN: the fold keeps the operand floor
    ///   (`300 - 50` stays u16) and widens only when the result outgrows
    ///   it (`255 + 1` is u16). It never narrows below the operands — a
    ///   suffix equal to the value's natural encoding emits no cast node
    ///, so a written type can be invisible here; the floor keeps
    ///   that spelling's width face intact.
    /// - At least one operand typed → CAP: the joined operand width caps
    ///   the result — the value must fit, otherwise the literal
    ///   expression is a compile error directing to a wider type. No
    ///   silent widening past a written type (`255u8 + 1u8` refuses).
    pub(crate) fn fold_uint_literal_result(
        typed: bool,
        target: ValueTy,
        value: u128,
    ) -> Ret<Box<FitIR>> {
        if typed {
            let max = target
                .uint_bits()
                .and_then(|bits| uint::max_value(bits.into()))
                .unwrap_or(u128::MAX);
            if value > max {
                return fail!(
                    "integer literal expression result {value} does not fit '{}' (max {max}) \
                     (a typed literal operation takes the widest operand width; \
                     write a wider type)",
                    target.name()
                );
            }
            // Same face as `emit_uint_literal`/G-09: `cast_literal_up`
            // emits ZERO instructions when the value's natural encoding
            // already sits at `target`, and the full cast when the target
            // is wider. User-written `as` lowering never passes here.
            return Ok(Self::cast_literal_up(push_num(value), target));
        }
        let natural = uint::natural_type(value);
        let ty = uint::common_type(target, natural).unwrap_or(natural);
        Ok(Self::emit_uint_literal(value, ty))
    }

    /// Function bodies and const definitions share both the math and the
    /// result width. The count never participates in width promotion.
    pub(crate) fn fold_uint_pair(
        op: OpTy,
        left: &FitIR,
        right: &FitIR,
        a: u128,
        b: u128,
        left_untyped: bool,
    ) -> Ret<Box<FitIR>> {
        let lt = Self::literal_produced_width(left);
        if uint::width_rule(op.bytecode()) == Some(uint::WidthRule::Left) {
            if !left_untyped {
                let bits = u32::from(lt.uint_bits().expect("integer literal"));
                let Some(value) = uint::evaluate(op.bytecode(), bits, a, b) else {
                    let error = shift_count_error(lt, b).expect("invalid shift count");
                    return fail!("invalid constant shift: {error}");
                };
                return Ok(Self::emit_uint_literal(value, lt));
            }
            // Untyped data can widen (1 << 10) up to u128. A sufficiently
            // large right shift gives zero, retaining the left width floor.
            let shifted = if op == OpTy::BSHL {
                if b >= 128 {
                    (a == 0).then_some(0)
                } else {
                    // `2^b` times `a`: `checked_mul` catches the result
                    // leaving u128 (Rust's `checked_shl` would silently
                    // discard the shifted-out high bits instead).
                    a.checked_mul(1u128 << b)
                }
            } else {
                Some(if b >= 128 { 0 } else { a >> b })
            };
            let Some(value) = shifted else {
                return fail!("integer literal expression exceeds u128");
            };
            return Self::fold_uint_literal_result(false, lt, value);
        }
        // Other operations retain their existing cast-based cap and join.
        let typed = Self::literal_suffix_floor(left).is_some()
            || Self::literal_suffix_floor(right).is_some();
        let rt = Self::literal_produced_width(right);
        let target = uint::common_type(lt, rt).expect("integer literals");
        let folded = match op {
            OpTy::DIV | OpTy::MOD if b == 0 => {
                // A constant zero divisor is a compile error — even in
                // a branch that may never execute (the old rule left it to
                // a runtime Arithmetic fault).
                return fail!(
                    "integer literal expression divides by zero: {a} {} 0 \
                     (constant division by zero is a compile error, \
                     even in code that may not execute)",
                    op.symbol()
                );
            }
            // Source literals use mathematical powers even for an exponent
            // beyond u32. The VM instead checks every exponent before POW.
            OpTy::POW if a <= 1 && b > u128::from(u32::MAX) => Some(a),
            _ => uint::evaluate(op.bytecode(), 128, a, b),
        };
        // Only ADD/SUB/MUL/POW can reach `None` here: the zero divisor
        // is rejected above and the bitwise ops are total.
        match folded {
            Some(value) => Self::fold_uint_literal_result(typed, target, value),
            None if op == OpTy::SUB => fail!(
                "integer literal expression underflows: {a} - {b} is negative \
                 (constant underflow is a compile error, even in \
                 code that may not execute)"
            ),
            None => fail!("integer literal expression exceeds u128"),
        }
    }

    /// is this node a named-constant reference marker (through any paren
    /// `IRNodeWrapOne` layers — `(X) + 1` still carries the marker)?
    /// Detection does NOT go through [`Self::literal_inner`]: the width
    /// machinery must see through the marker, while this check must see the
    /// marker itself.
    fn is_const_ref_node(node: &FitIR) -> bool {
        let mut node = node;
        while let Some(w) = node.as_wrap_one() {
            node = w.node.as_ref();
        }
        node.as_const_ref().is_some()
    }

    fn combine_uint_literals(
        &mut self,
        op: OpTy,
        left: Box<FitIR>,
        right: Box<FitIR>,
        left_untyped: bool,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<UintLiteralCombine> {
        // A named-constant reference is a read-only
        // variable face — folding happens between bare literals only, so any
        // pair carrying a constant reference keeps BOTH operands raw (the
        // reference's own push+cast chain and the other side untouched). Two
        // carve-outs, both pre-C8 faces that survive:
        // - comparisons still get their width-alignment casts (plan C8:
        //   "width-alignment casts inside comparisons are kept") — they align
        //   the runtime
        //   op's operand widths exactly as the bare-literal face does;
        // - the provable-failure diagnostic runs below (warning only — the
        //   operation is still emitted and will fault at runtime).
        if Self::is_const_ref_node(left.as_ref()) || Self::is_const_ref_node(right.as_ref()) {
            if matches!(
                op,
                OpTy::EQ | OpTy::NEQ | OpTy::LT | OpTy::LE | OpTy::GT | OpTy::GE
            ) {
                let (subx, suby) = Self::align_uint_literal_widths(left, right);
                return Ok(UintLiteralCombine::Keep(subx, suby));
            }
            if !matches!(op, OpTy::CAT) {
                self.warn_const_op_provable_failure(op, left.as_ref(), right.as_ref(), policy);
            }
            return Ok(UintLiteralCombine::Keep(left, right));
        }
        if !Self::is_uint_literal_node(left.as_ref()) || !Self::is_uint_literal_node(right.as_ref())
        {
            return Ok(UintLiteralCombine::Keep(left, right));
        }
        let (Some(left_value), Some(right_value)) = (
            crate::lang::ir_literal_value(Self::literal_inner(left.as_ref()), policy)?,
            crate::lang::ir_literal_value(Self::literal_inner(right.as_ref()), policy)?,
        ) else {
            return Ok(UintLiteralCombine::Keep(left, right));
        };
        let (Ok(a), Ok(b)) = (left_value.extract_u128(), right_value.extract_u128()) else {
            return Ok(UintLiteralCombine::Keep(left, right));
        };
        // C3/C8 shared fold math — the SAME evaluator the constant
        // definition sites run (`lang/const_expr.rs`), so definition-site
        // constant expressions and body literal pairs can never disagree.
        // Only the folding ops enter it: comparisons and `++` keep their
        // runtime-op faces below.
        if matches!(
            op,
            OpTy::ADD
                | OpTy::SUB
                | OpTy::MUL
                | OpTy::DIV
                | OpTy::MOD
                | OpTy::POW
                | OpTy::BAND
                | OpTy::BXOR
                | OpTy::BOR
                | OpTy::BSHL
                | OpTy::BSHR
        ) {
            // DEF-h1-1: the C3 fold face answers at the expression cursor —
            // same placement law the parse errors use.
            let node = Self::fold_uint_pair(op, &*left, &*right, a, b, left_untyped)
                .map_err(|e| self.err_here(e.to_string()))?;
            return Ok(UintLiteralCombine::Folded(node));
        }
        if matches!(op, OpTy::CAT) {
            return Ok(UintLiteralCombine::Keep(left, right));
        }
        // Comparisons stay a runtime op over width-aligned literal faces
        // (plan C8: the compare width-alignment casts survive the fold law).
        let (subx, suby) = Self::align_uint_literal_widths(left, right);
        Ok(UintLiteralCombine::Keep(subx, suby))
    }

    /// A named constant at a use site keeps its runtime operation. Warn
    /// about provable faults using the same width and count checks as the
    /// interpreter, while leaving the emitted operands intact.
    fn warn_const_op_provable_failure(
        &mut self,
        op: OpTy,
        left: &FitIR,
        right: &FitIR,
        policy: &chain_policy::ChainPolicy,
    ) {
        let (Ok(Some(lval)), Ok(Some(rval))) = (
            crate::lang::ir_literal_value(Self::literal_inner(left), policy),
            crate::lang::ir_literal_value(Self::literal_inner(right), policy),
        ) else {
            return;
        };
        let Some(desc) = const_op_runtime_fault(op, &lval, &rval) else {
            return;
        };
        let hint = if matches!(op, OpTy::BSHL | OpTy::BSHR) {
            "reduce the shift amount or widen the left operand"
        } else {
            "compute it over bare literals or widen the constants"
        };
        self.emit.warnings.push(format!(
            "constant expression provably fails at runtime: {desc} \
             (named-constant operands are read-only variables at use sites — \
             the operation is emitted unfolded and will fault; \
             {hint})"
        ));
    }

    fn align_uint_literal_widths(left: Box<FitIR>, right: Box<FitIR>) -> (Box<FitIR>, Box<FitIR>) {
        let left_ty = Self::literal_produced_width(left.as_ref());
        let right_ty = Self::literal_produced_width(right.as_ref());
        let ty = uint::common_type(left_ty, right_ty).expect("literal widths");
        (
            Self::cast_literal_up(left, ty),
            Self::cast_literal_up(right, ty),
        )
    }

    pub(crate) fn emit_uint_literal(value: u128, ty: ValueTy) -> Box<FitIR> {
        Self::cast_literal_up(push_num(value), ty)
    }

    fn is_uint_literal_node(node: &FitIR) -> bool {
        use Bytecode::*;
        let node = Self::literal_inner(node);
        if let Some(leaf) = node.as_leaf() {
            return matches!(leaf.inst, P0 | P1 | P2 | P3);
        }
        if let Some(p) = node.as_param1() {
            return p.inst == PU8;
        }
        if let Some(p) = node.as_param2() {
            return p.inst == PU16;
        }
        if let Some(single) = node.as_single() {
            return matches!(single.inst, CU8 | CU16 | CU32 | CU64 | CU128);
        }
        false
    }

    /// `100u64` is a cast wrapped around the number's own encoding.
    /// A bare `70000` is itself a `CU32` of raw bytes, and is not a suffix.
    pub(crate) fn literal_suffix_floor(node: &FitIR) -> Option<ValueTy> {
        use Bytecode::*;
        let node = Self::literal_inner(node);
        let single = node.as_single()?;
        let ty = match single.inst {
            CU8 => ValueTy::U8,
            CU16 => ValueTy::U16,
            CU32 => ValueTy::U32,
            CU64 => ValueTy::U64,
            CU128 => ValueTy::U128,
            _ => return None,
        };
        let child = single.subx.as_ref();
        let natural_wide = child.as_params().is_some_and(|params| params.inst == PBUF);
        if natural_wide { None } else { Some(ty) }
    }

    pub(crate) fn literal_produced_width(node: &FitIR) -> ValueTy {
        use Bytecode::*;
        let node = Self::literal_inner(node);
        if let Some(floor) = Self::literal_suffix_floor(node) {
            return floor;
        }
        if let Some(leaf) = node.as_leaf()
            && matches!(leaf.inst, P0 | P1 | P2 | P3)
        {
            return ValueTy::U8;
        }
        if let Some(p) = node.as_param1()
            && p.inst == PU8
        {
            return ValueTy::U8;
        }
        if let Some(p) = node.as_param2()
            && p.inst == PU16
        {
            return ValueTy::U16;
        }
        if let Some(single) = node.as_single() {
            return match single.inst {
                CU32 => ValueTy::U32,
                CU64 => ValueTy::U64,
                CU128 => ValueTy::U128,
                _ => ValueTy::U8,
            };
        }
        ValueTy::U8
    }

    pub(crate) fn cast_literal_up(node: Box<FitIR>, ty: ValueTy) -> Box<FitIR> {
        if Self::literal_produced_width(node.as_ref()).uint_bits() >= ty.uint_bits() {
            node
        } else {
            Self::build_cast_node(node, ty)
        }
    }

    /// The literal face of a node: through paren wraps AND through the C8
    /// named-constant-reference marker — the width/suffix/value machinery
    /// (`literal_produced_width`, `literal_suffix_floor`,
    /// `ir_literal_value` callers) sees the const's own push+cast chain.
    /// Fold-participant detection is the SEPARATE `is_const_ref_node`
    /// (it must see the marker, not through it).
    fn literal_inner(mut node: &FitIR) -> &FitIR {
        loop {
            if let Some(wrap) = node.as_wrap_one() {
                node = wrap.node.as_ref();
            } else if let Some(cr) = node.as_const_ref() {
                node = cr.node.as_ref();
            } else {
                break;
            }
        }
        node
    }

    /// Cast instruction the `as <ty>` arm would build for `target_ty`
    /// (None for types without a literal cast instruction).
    fn target_cast_inst(target_ty: ValueTy) -> Option<Bytecode> {
        crate::ir::cast_opcode(target_ty)
    }

    /// Cast instruction of a literal-shaped node (behind any parens), if it is one.
    fn literal_cast_inst(node: &FitIR) -> Option<Bytecode> {
        use Bytecode::*;
        let inner = Self::literal_inner(node);
        inner.as_single().and_then(|single| match single.inst {
            CU8 | CU16 | CU32 | CU64 | CU128 | CBYTES => Some(single.inst),
            _ => None,
        })
    }

    fn parse_prefix_expr(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<ParsedExpr> {
        let token = self.cursor.next()?;
        let untyped_uint = matches!(token, Token::Integer(_) | Token::Character(_));
        let node: Ret<Box<FitIR>> = match token {
            Token::Identifier(id) => self.parse_identifier_expr(id, policy),
            // §7.3.1: a raw identifier is the identifier at every
            // expression/name position — same text, same resolution.
            Token::RawIdentifier(id) => self.parse_identifier_expr(id, policy),
            Token::Keyword(KwTy::This) => self.parse_identifier_expr("this".to_string(), policy),
            Token::Keyword(KwTy::Self_) => self.parse_identifier_expr("self".to_string(), policy),
            Token::Keyword(KwTy::Upper) => self.parse_identifier_expr("upper".to_string(), policy),
            Token::Keyword(KwTy::Super) => self.parse_identifier_expr("super".to_string(), policy),
            Token::Keyword(KwTy::Tuple) => self.parse_tuple_literal(policy),
            Token::Integer(n) => Ok(push_num(n)),
            Token::IntegerWithSuffix(n, kw) => self.parse_integer_with_suffix_literal(n, kw),
            Token::Character(b) => Ok(push_num(b as u128)),
            Token::Address(addr) => Ok(push_addr(addr)),
            Token::Bytes(bytes) => push_bytes(&bytes),
            Token::Partition('(') => return self.parse_group_expr(policy),
            Token::Partition('[') => self.parse_list_literal(policy),
            Token::Partition('{') => {
                self.cursor.rewind_one();
                let result = self.mode.expect_retval && !self.cursor.nonfinal_leave_block();
                Ok(crate::ir::boxed(self.parse_group_block(result, policy)?))
            }
            Token::Operator(OpTy::NOT) | Token::Keyword(KwTy::Not) => {
                let expr = self.parse_expr_bp(OpTy::NOT.next_min_prec(), policy)?.node;
                expr.checkretval()?;
                Ok(push_single(Bytecode::NOT, expr))
            }
            Token::Keyword(KwTy::If) => self.parse_if_expr(policy),
            Token::Keyword(KwTy::While) => self.parse_while_expr(policy),
            Token::Keyword(KwTy::Ext) => {
                self.parse_ext_receiver_call("ext(index) call format invalid", policy)
            }
            Token::Keyword(KwTy::Call) => self.parse_generic_call_expr(policy),
            Token::Keyword(KwTy::CodeCall) => self.parse_codecall_expr(policy),
            Token::Keyword(KwTy::CallExt) => self.parse_short_lib_call_invoke(
                Bytecode::CALLEXT,
                "callext body",
                "callext target format invalid",
                CallSpec::callext,
                policy,
            ),
            Token::Keyword(KwTy::CallExtView) => self.parse_short_lib_call_invoke(
                Bytecode::CALLEXTVIEW,
                "callextview body",
                "callextview target format invalid",
                CallSpec::callextview,
                policy,
            ),
            Token::Keyword(KwTy::CallUseView) => self.parse_short_lib_call_invoke(
                Bytecode::CALLUSEVIEW,
                "calluseview body",
                "calluseview target format invalid",
                CallSpec::calluseview,
                policy,
            ),
            Token::Keyword(KwTy::CallUsePure) => self.parse_short_lib_call_invoke(
                Bytecode::CALLUSEPURE,
                "callusepure body",
                "callusepure target format invalid",
                CallSpec::callusepure,
                policy,
            ),
            Token::Keyword(KwTy::CallThis) => self.parse_short_local_call_invoke(
                Bytecode::CALLTHIS,
                "callthis body",
                "callthis target format invalid",
                CallSpec::callthis,
                policy,
            ),
            Token::Keyword(KwTy::CallSelf) => self.parse_short_local_call_invoke(
                Bytecode::CALLSELF,
                "callself body",
                "callself target format invalid",
                CallSpec::callself,
                policy,
            ),
            Token::Keyword(KwTy::CallSuper) => self.parse_short_local_call_invoke(
                Bytecode::CALLSUPER,
                "callsuper body",
                "callsuper target format invalid",
                CallSpec::callsuper,
                policy,
            ),
            Token::Keyword(KwTy::CallSelfView) => self.parse_short_local_call_invoke(
                Bytecode::CALLSELFVIEW,
                "callselfview body",
                "callselfview target format invalid",
                CallSpec::callselfview,
                policy,
            ),
            Token::Keyword(KwTy::CallSelfPure) => self.parse_short_local_call_invoke(
                Bytecode::CALLSELFPURE,
                "callselfpure body",
                "callselfpure target format invalid",
                CallSpec::callselfpure,
                policy,
            ),
            Token::Keyword(KwTy::List) => self.parse_keyword_list_literal(policy),
            Token::Keyword(KwTy::Map) => self.parse_map_literal(policy),
            Token::Keyword(KwTy::Nil) => Ok(push_nil()),
            Token::Keyword(KwTy::True) => Ok(push_inst(Bytecode::PTRUE)),
            Token::Keyword(KwTy::False) => Ok(push_inst(Bytecode::PFALSE)),
            Token::Operator(op) => Err(self.err_here(format!(
                "operator '{}' cannot start expression",
                op.symbol()
            ))),
            other => {
                // the §7.3-upgraded keywords at an expression /
                // Reference-form struct construction `ref Name { .. }` (plan
                // §8.2/R1/C4): `ref` is exclusive to structs (rejects
                // `ref list`/`ref map`/`ref tuple`).
                if matches!(&other, Token::Keyword(KwTy::Ref)) {
                    match self.cursor.peek() {
                        Some(Token::Keyword(KwTy::List | KwTy::Map | KwTy::Tuple)) => {
                            let kw = self.cursor.next()?;
                            return Err(self.err_here(format!(
                                "`ref` is exclusive to struct types: {} is already a container \
                                 type",
                                crate::lang::token_desc(&kw)
                            )));
                        }
                        Some(Token::Identifier(_) | Token::RawIdentifier(_))
                            if !self.in_cond_block_ctx()
                                && matches!(
                                    self.cursor.peek_at(1),
                                    Some(Token::Partition('{'))
                                ) =>
                        {
                            let name_tok = self.cursor.next()?;
                            let name = name_tok.ident_text().unwrap().to_string();
                            return self
                                .parse_ref_struct_literal(name, policy)
                                .map(ParsedExpr::from_node);
                        }
                        _ => {}
                    }
                }
                // name position answer the diagnostic with the backtick
                // escape. Every other token keeps the generic error (the
                // `include` pins assert on it).
                if let Token::Keyword(kw) = &other
                    && matches!(
                        kw,
                        KwTy::Ref
                            | KwTy::Inline
                            | KwTy::Define
                            | KwTy::Macro
                            | KwTy::Debug
                            | KwTy::Release
                            | KwTy::Rv64im
                            | KwTy::Account
                    )
                {
                    let name = crate::lang::kw_source_spelling(*kw);
                    return Err(self.err_here(format!(
                        "reserved keyword '{name}' cannot be used here unescaped — '{name}' \
                         is a reserved keyword; write the name as `{name}` \
                         (backtick raw identifier) or rename it"
                    )));
                }
                Err(self.err_here(format!(
                    "unsupported token {}",
                    crate::lang::token_desc(&other)
                )))
            }
        };
        Ok(ParsedExpr {
            node: node?,
            untyped_uint,
        })
    }

    fn parse_identifier_expr(
        &mut self,
        id: String,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        if start_with_char(&id, '$') {
            let stripped = id.trim_start_matches('$');
            if stripped == "param" {
                return self.parse_param_stmt();
            }
        }
        match self.cursor.peek() {
            Some(Token::Partition('(')) => self.parse_free_call(id, policy),
            // P-literal / C3: `Name { .. }` at a value position is
            // the ONE composite-construction head. A declared struct name
            // constructs the value form; an undeclared name is a compile
            // error — it NEVER falls back to a map literal (a typo'd
            // constructor must not silently produce a runtime-keyed map).
            // Inside an `if`/`while` condition the `{` keeps its block
            // reading (`if x {` — the parser-side twin of the debug_flavor
            // ExprCtx arbitration).
            Some(Token::Partition('{')) if !self.in_cond_block_ctx() => {
                match self.struct_schema(&id) {
                    // The construction consumes the `{` itself.
                    Some(schema) => self.parse_struct_construction(schema, policy),
                    None => Err(self.err_here(format!(
                        "'{id}' is not a declared struct — a '{{'-braced literal after an \
                         undeclared name is a compile error and never falls back to a map \
                         literal; declare the struct, fix the spelling, or \
                         write map {{ .. }} for a runtime-keyed map"
                    ))),
                }
            }
            Some(Token::Keyword(sep @ (KwTy::Dot | KwTy::Colon | KwTy::DColon))) => {
                if *sep == KwTy::Colon && self.mode.ternary_true_branch {
                    return self.link_symbol(&id);
                }
                // §8.6 (pre-M2): `name.field` without call parentheses is a
                // field-access suffix, not a selector call. Selector
                // receivers (`self` / `this` / `upper` / `super`) keep the
                // call dispatch unconditionally — their bare-keyword selector
                // exemption (§9.13①) is untouched — and a plain identifier
                // keeps it only in the `name.selector(..)` shape.
                if *sep == KwTy::Dot
                    && !matches!(id.as_str(), "self" | "this" | "upper" | "super")
                    && !Self::dot_selector_call_form(&self.cursor)
                {
                    self.cursor.next()?;
                    let left = self.link_symbol(&id)?;
                    return self.parse_field_suffix(left);
                }
                let sep = *sep;
                self.cursor.next()?;
                self.parse_identifier_receiver_call(id, sep, policy)
            }
            _ => self.link_symbol(&id),
        }
    }

    /// True at a cursor positioned on `.` when the upcoming shape is the
    /// receiver-call `name.selector(..)` — the token after the dot is one of
    /// the selector spellings [`Syntax::parse_call_selector_token`] consumes
    /// (identifier / raw identifier / bare-keyword pass-through / 4-byte or
    /// integer raw selector) and the call parentheses follow. Any other shape
    /// after the dot is the field-access suffix.
    fn dot_selector_call_form(cursor: &Cursor) -> bool {
        if !matches!(cursor.peek(), Some(Token::Keyword(KwTy::Dot))) {
            return false;
        }
        match cursor.peek_at(1) {
            Some(
                Token::Identifier(_)
                | Token::RawIdentifier(_)
                | Token::Keyword(_)
                | Token::Bytes(_)
                | Token::Integer(_),
            ) => {}
            _ => return false,
        }
        matches!(cursor.peek_at(2), Some(Token::Partition('(')))
    }

    /// `base.field` — the postfix field-access suffix (plan §8.6: `r.a.x`,
    /// `l[0].x`, `(e).x`, `f(k).x` chains). The generic pre-M2 layer lowers
    /// a field read to the same `ITEMGET` node `base["field"]` builds (the
    /// P-key runtime side); the M2 struct milestone replaces the lowering for
    /// struct receivers with the schema index. The field name must be an
    /// identifier (raw identifiers take their text); a bare keyword answers
    /// with the backtick hint.
    fn parse_field_suffix(&mut self, left: Box<FitIR>) -> Ret<Box<FitIR>> {
        let name = self.expect_ident_name("field name")?;
        left.checkretval()?;
        self.field_access_link(left, name)
    }

    /// One `.name` link. A struct-typed receiver resolves the
    /// schema path: fixed leaves read at the flattened constant offset
    ///, nested hops flatten onto the same base, varlen `bytes`
    /// fields walk the prefix chain. Every other receiver keeps the generic
    /// pre-M2 lowering (`.field` ≡ `["field"]` — map receivers are the real
    /// semantics; F's characterization twins stay byte-identical there).
    fn field_access_link(&mut self, left: Box<FitIR>, name: String) -> Ret<Box<FitIR>> {
        match self.l1_of(left.as_ref()) {
            crate::ir::L1Ty::Struct(schema) => self.struct_field_read(left, schema, name),
            crate::ir::L1Ty::RefStruct(schema) => self.ref_struct_field_read(left, schema, name),
            _ => {
                let field = push_bytes(name.as_bytes())?;
                Ok(crate::ir::boxed(IRNodeDouble {
                    hrtv: true,
                    inst: Bytecode::ITEMGET,
                    subx: left,
                    suby: field,
                }))
            }
        }
    }

    /// L1 inferred type of an already-parsed expression node:
    /// typed wrappers win, then slot GETs (the sideband), then the scalar
    /// cast/literal width machinery.
    ///
    /// C2 scheme 1 (2026-12-04, modeling-debt convergence): every opcode-carrier
    /// shape classifies **exhaustively** — its own modeled rules first, then a
    /// delegation to `unmodeled_opcode_l1` (a wildcard-free `Bytecode` match
    /// that consults the `IrFn` L1 table and answers `Opaque` for everything
    /// else). Nothing falls through to a silent `Unknown` any more: a new
    /// opcode or `IrFn` variant fails this build until classified, and an
    /// unmodeled shape is `L1Ty::Opaque` (Dynamic treatment). `Unknown` is
    /// reserved for modeled-rule violations (e.g. `Point + 1`, cross-cluster
    /// arithmetic) and keeps the hard compile error.
    pub(super) fn l1_of(&self, node: &FitIR) -> crate::ir::L1Ty {
        use Bytecode::*;
        if let Some(t) = node.as_typed() {
            return t.l1.clone();
        }
        if let Some(w) = node.as_wrap_one() {
            return self.l1_of(w.node.as_ref());
        }
        // A named-constant reference is transparent for the L1 sideband —
        // the const's chain carries its own scalar face (the declared/produced
        // width), so G4 cluster checks and framed-call argument checks see
        // exactly what they saw pre-C8 (the inlined literal face).
        if let Some(cr) = node.as_const_ref() {
            return self.l1_of(cr.node.as_ref());
        }
        if let Some(f) = node.as_field_read() {
            return f.l1.clone();
        }
        if let Some(sb) = node.as_splice_body()
            && let Some(last) = sb.subs.last()
        {
            // The fall-through value alone cannot establish the result type
            // when earlier paths write to the same result slot.
            if sb.result_slot().is_some() {
                return L1Ty::Opaque;
            }
            return self.l1_of(last.as_ref());
        }
        if let Some(arr) = node.as_array() {
            if arr.subs.len() == 1 {
                return self.l1_of(arr.subs[0].as_ref());
            }
            if arr.inst == IRBLOCKR
                && let Some(last) = arr.subs.last()
            {
                return self.l1_of(last.as_ref());
            }
            // Multi-sub statement arrays / IRBLOCK carry no value type
            // (table-unmodeled shape -> Opaque).
            return crate::ir::L1Ty::Opaque;
        }
        if let Some(s) = node.as_single() {
            return match s.inst {
                IRBLOCKR | IRLIST => self.l1_of(s.subx.as_ref()),
                NOT | TLIST | TMAP | TNIL => crate::ir::L1Ty::Scalar(ValueTy::Bool),
                // Literal cast wrappers (`push_num` wide literals and the
                // `1u64` suffix form): the width is the cast's own.
                CU8 => crate::ir::L1Ty::Scalar(ValueTy::U8),
                CU16 => crate::ir::L1Ty::Scalar(ValueTy::U16),
                CU32 => crate::ir::L1Ty::Scalar(ValueTy::U32),
                CU64 => crate::ir::L1Ty::Scalar(ValueTy::U64),
                CU128 => crate::ir::L1Ty::Scalar(ValueTy::U128),
                CBYTES => crate::ir::L1Ty::Scalar(ValueTy::Bytes),
                inst => super::call::unmodeled_opcode_l1(inst),
            };
        }
        if let Some(p) = node.as_params() {
            return match p.inst {
                // Bytes literals (`push_bytes`).
                PBUF | PBUFL => crate::ir::L1Ty::Scalar(ValueTy::Bytes),
                inst => super::call::unmodeled_opcode_l1(inst),
            };
        }
        if let Some(p) = node.as_param1() {
            return match p.inst {
                GET => self.slot_ty(p.para),
                // `push_num`'s 4..=255 literal.
                PU8 => crate::ir::L1Ty::Scalar(ValueTy::U8),
                inst => {
                    // Catalog builtins ride this shape (NTENV/ACTENV/ACTVIEW/
                    // ACTION; D6: wildcard, no exhaustive obligation).
                    super::call::builtin_param1_l1(self.hosts, p)
                        .unwrap_or_else(|| super::call::unmodeled_opcode_l1(inst))
                }
            };
        }
        if let Some(p) = node.as_param2() {
            return match p.inst {
                // `PU16` literals (push_num 256..=65535) — covered by the
                // literal width mechanism pre-C2.
                PU16 => crate::ir::L1Ty::Scalar(ValueTy::U16),
                inst => super::call::unmodeled_opcode_l1(inst),
            };
        }
        if let Some(d) = node.as_double() {
            return self.double_node_l1(d);
        }
        if let Some(tr) = node.as_triple() {
            return self.triple_node_l1(tr);
        }
        if let Some(leaf) = node.as_leaf() {
            return match leaf.inst {
                PNBUF => crate::ir::L1Ty::Scalar(ValueTy::Bytes),
                PNIL => crate::ir::L1Ty::Scalar(ValueTy::Nil),
                // Bool literals (`true` / `false`).
                PTRUE | PFALSE => crate::ir::L1Ty::Scalar(ValueTy::Bool),
                // Bare numeric literals 0..=3 (the existing width mechanism,
                // item 3).
                P0 | P1 | P2 | P3 => crate::ir::L1Ty::Scalar(ValueTy::U8),
                GET0 => self.slot_ty(0),
                GET1 => self.slot_ty(1),
                GET2 => self.slot_ty(2),
                GET3 => self.slot_ty(3),
                inst => super::call::unmodeled_opcode_l1(inst),
            };
        }
        if let Some(ct) = node.as_param1_single() {
            return match ct.inst {
                // CTO wrappers (bool/address casts): the result type is the
                // immediate. A corrupt immediate (never parse-reachable) is
                // an unmodeled shape.
                CTO => match crate::value::ValueTy::build(ct.para) {
                    Ok(ty) => crate::ir::L1Ty::Scalar(ty),
                    Err(_) => super::call::unmodeled_opcode_l1(CTO),
                },
                // TIS checks.
                TIS => crate::ir::L1Ty::Scalar(ValueTy::Bool),
                inst => {
                    // Catalog builtins ride this shape (NTFUNC/NTCTL/ACTVIEW/
                    // ACTION; D6: wildcard).
                    super::call::builtin_param1_single_l1(self.hosts, ct)
                        .unwrap_or_else(|| super::call::unmodeled_opcode_l1(inst))
                }
            };
        }
        // Other wrapper shapes (Quad/Quint/Param1Double/…, fragments): no
        // expression producer is modeled on them; `builtin_node_l1` answers
        // any exotic builtin carrier and everything else is Opaque.
        super::call::builtin_node_l1(self.hosts, node).unwrap_or(crate::ir::L1Ty::Opaque)
    }

    /// Binary-op shape: modeled rules first — arithmetic on uint scalars
    /// (left width for shifts, widest otherwise), comparisons/logic, `CAT`;
    /// a modeled rule whose operands violate it stays `Unknown` (hard
    /// error, e.g. `Point + 1`); everything
    /// else delegates to the exhaustive classifier (the IrFn table answers
    /// for its opcodes).
    fn double_node_l1(&self, d: &IRNodeDouble) -> crate::ir::L1Ty {
        use Bytecode::*;
        match d.inst {
            ADD | SUB | MUL | DIV | MOD | POW | BSHL | BSHR | BAND | BOR | BXOR => {
                if let (Some(a), Some(b)) = (
                    self.l1_of(d.subx.as_ref()).scalar(),
                    self.l1_of(d.suby.as_ref()).scalar(),
                ) && let Some(common) = uint::common_type(a, b)
                {
                    let result = match uint::width_rule(d.inst) {
                        Some(uint::WidthRule::Left) => a,
                        _ => common,
                    };
                    return crate::ir::L1Ty::Scalar(result);
                }
                // Modeled rule, operands violate it (`Point + 1`): Unknown.
                crate::ir::L1Ty::Unknown
            }
            EQ | NEQ | LT | LE | GT | GE | AND | OR => crate::ir::L1Ty::Scalar(ValueTy::Bool),
            CAT => crate::ir::L1Ty::Scalar(ValueTy::Bytes),
            // reading `l[i]` → `T`, `m[k]` → `V`
            // directly from the unwrapped `ITEMGET` node (preserves
            // `l[i] = v`, `l[i].x = v`, and rv64 lowering with zero bytes).
            // A known receiver that cannot be indexed is a modeled-rule
            // violation (`Point[0]` → Unknown); a merely-unpinned receiver
            // (`d[0]` on a bare `list`) is a table-unmodeled shape (delegate).
            ITEMGET => match self.l1_of(d.subx.as_ref()) {
                crate::ir::L1Ty::List(elem) => elem.to_l1(),
                crate::ir::L1Ty::Map(_, val) => val.to_l1(),
                recv if recv.is_known() => crate::ir::L1Ty::Unknown,
                _ => super::call::unmodeled_opcode_l1(ITEMGET),
            },
            inst => super::call::unmodeled_opcode_l1(inst),
        }
    }

    /// Ternary shape: `CHOOSE`/`IRIFR` propagate the branch type when
    /// both branches agree exactly (degrade to `Dynamic`), `ITEMSET` keeps
    /// its container receiver; the rest delegates.
    fn triple_node_l1(&self, tr: &IRNodeTriple) -> crate::ir::L1Ty {
        use Bytecode::*;
        match tr.inst {
            CHOOSE | IRIFR => {
                let a = self.l1_of(tr.suby.as_ref());
                let b = self.l1_of(tr.subz.as_ref());
                if a.exact_eq(&b) {
                    a
                } else {
                    crate::ir::L1Ty::Dynamic
                }
            }
            ITEMSET => {
                let recv = self.l1_of(tr.subx.as_ref());
                if recv.is_container() {
                    recv
                } else {
                    // Pre-C2 fall-through consulted the builtin table here
                    // (item_set -> Compo); the delegation keeps that verdict.
                    super::call::unmodeled_opcode_l1(ITEMSET)
                }
            }
            inst => super::call::unmodeled_opcode_l1(inst),
        }
    }

    /// The receiver kind of a field-access base (write-back law).
    fn field_base_kind(node: &FitIR) -> crate::ir::FieldBaseKind {
        use Bytecode::*;
        if let Some(leaf) = node.as_leaf() {
            let idx = match leaf.inst {
                GET0 => Some(0u8),
                GET1 => Some(1u8),
                GET2 => Some(2u8),
                GET3 => Some(3u8),
                _ => None,
            };
            if let Some(idx) = idx {
                return crate::ir::FieldBaseKind::Slot(idx);
            }
        }
        if let Some(p) = node.as_param1()
            && p.inst == GET
        {
            return crate::ir::FieldBaseKind::Slot(p.para);
        }
        if let Some(d) = node.as_double()
            && d.inst == ITEMGET
        {
            return crate::ir::FieldBaseKind::ItemGet;
        }
        crate::ir::FieldBaseKind::Opaque
    }

    fn parse_integer_with_suffix_literal(&mut self, n: u128, kw: KwTy) -> Ret<Box<FitIR>> {
        let num_node = push_num(n);
        let token = Token::Keyword(kw);
        let Some((ty, inst)) = Self::parse_uint_suffix_cast(&token) else {
            return Ok(num_node);
        };
        Self::check_uint_literal_overflow(n, ty).map_err(|e| self.err_here(e.to_string()))?;
        // `push_num` already wraps range-wide literals in their natural cast
        // (`1e29u128` → CU128(PBUF)); the suffix must not stack a second one,
        // or the decompiled text and the source would compile to different IR.
        if Self::literal_cast_inst(num_node.as_ref()) == Some(inst) {
            return Ok(num_node);
        }
        Ok(push_single(inst, num_node))
    }

    fn parse_group_expr(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<ParsedExpr> {
        let Some(mut expr) = self.with_ternary_true_branch(false, |s| {
            s.with_expect_retval(true, |s| s.parse_item_with_literal_kind(policy))
        })?
        else {
            return fail!("does not match next syntax node");
        };
        expr.node.checkretval()?;
        self.cursor
            .expect_partition(')', "(..) expression format invalid")?;
        expr.node = crate::ir::boxed(IRNodeWrapOne { node: expr.node });
        Ok(expr)
    }

    fn parse_list_container(
        &mut self,
        open: char,
        close: char,
        err_msg: &'static str,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        let subs = self.parse_value_container(open, close, err_msg, policy)?;
        self.build_list_node(subs)
    }

    fn parse_list_literal(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        let subs = self.parse_opened_value_container(']', "list literal format invalid", policy)?;
        self.build_list_node(subs)
    }

    fn parse_keyword_list_literal(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        self.parse_list_container('{', '}', "list statement format invalid", policy)
    }

    /// `tuple { a, b, c }` is the one composite tuple
    /// production — the same `head "{" items "}"` family as `list { .. }` /
    /// `map { .. }`. The call-shaped `tuple(a, b)` form is retired with a
    /// directed error (same law as the §7.2 `inner` retirement), and the
    /// empty form is rejected at parse time (a zero-width tuple has no value
    /// family). The lowered bytes equal the retired call form's: values in
    /// order, then the element count and `PACKTUPLE`.
    fn parse_tuple_literal(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        if matches!(self.cursor.peek(), Some(Token::Partition('('))) {
            return Err(self.err_here(
                "'tuple(a, b)' is retired — write the composite literal `tuple { a, b }` \
                 (`[a, b]` stays the list shorthand)",
            ));
        }
        let subs =
            self.parse_value_container('{', '}', "tuple statement format invalid", policy)?;
        if subs.is_empty() {
            return Err(
                self.err_here("tuple { } cannot be empty — a tuple needs at least one element")
            );
        }
        super::call::pack_explicit_tuple(subs)
    }

    fn parse_map_literal(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        use Bytecode::*;
        let pairs = self.parse_key_value_container('{', '}', "map format invalid", policy)?;
        let mut subs = Vec::with_capacity(pairs.len() * 2 + 2);
        for (key, value) in pairs {
            subs.push(key);
            subs.push(value);
        }
        if subs.is_empty() {
            return Ok(push_inst(NEWMAP));
        }
        let count = subs.len();
        subs.push(push_num(count as u128));
        subs.push(push_inst(PACKMAP));
        Ok(crate::ir::boxed(Self::build_irlist(subs)?))
    }

    fn parse_if_expr(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        // The condition's `{` opens the block — never a `Name { .. }`
        // composite literal (`if x { .. }` reads the block).
        let cond = self.with_cond_block_ctx(true, |s| s.parse_required_item(policy))?;
        cond.checkretval()?;
        let keep_retval = self.mode.expect_retval;
        // A spliced helper used in expression position (`signed(a) == 1`)
        // still contains statement `if cond { return 1 }` without else,
        // followed by a later `return`. Parse that as a statement if so
        // `return` inside is an early splice exit. `if … else …`
        // as the whole helper body stays an if-expression (golden tests).
        let has_else = self.cursor.group_followed_by_else();
        let keep_retval = keep_retval && (has_else || !self.cursor.nonfinal_leave_block());
        let then_keep = keep_retval && has_else;
        let before = self.slot_tys.clone();
        let then_block = crate::ir::boxed(self.parse_group_block(then_keep, policy)?);
        let after_then = self.slot_tys.clone();
        let then_term = Self::is_strong_terminator(&*then_block)
            || (self.mode.in_splice && super::splice::splice_terminates(&*then_block));
        let mut node = IRNodeTriple {
            hrtv: then_keep,
            inst: maybe!(then_keep, Bytecode::IRIFR, Bytecode::IRIF),
            subx: cond,
            suby: then_block,
            subz: IRNodeLeaf::nop_box(),
        };
        if !self.cursor.eat_keyword(KwTy::Else) {
            if keep_retval && !self.mode.in_splice {
                return Err(self.err_here(
                    "if expression must have else branch; hint: add `else { .. }`                      or use the statement form",
                ));
            }
            // Plan control-flow join: if the then-branch does not
            // terminate, join outer unannotated slot types with pre-if state
            // (mismatches degrade to Dynamic).
            self.slot_tys = if then_term {
                before
            } else {
                self.join_slot_tys(&before, &after_then)
            };
            return Ok(crate::ir::boxed(node));
        }
        // Else branch sees the pre-if slot types, not then-branch mutations.
        self.slot_tys = before;
        node.subz = if self.cursor.eat_keyword(KwTy::If) {
            self.with_expect_retval(keep_retval, |s| s.parse_if_expr(policy))?
        } else {
            crate::ir::boxed(self.parse_group_block(keep_retval, policy)?)
        };
        let after_else = self.slot_tys.clone();
        let else_term = Self::is_strong_terminator(&*node.subz)
            || (self.mode.in_splice && super::splice::splice_terminates(&*node.subz));
        self.slot_tys = match (then_term, else_term) {
            (true, false) => after_else,
            (false, true) => after_then,
            (false, false) => self.join_slot_tys(&after_then, &after_else),
            (true, true) => after_else,
        };
        Ok(crate::ir::boxed(node))
    }

    fn parse_while_expr(&mut self, policy: &chain_policy::ChainPolicy) -> Ret<Box<FitIR>> {
        // Plan control-flow join for loops: if the loop body
        // heterogeneously reassigns any outer unannotated variable, that slot
        // must be treated as `Dynamic` both inside the loop body (for back-edge
        // iterations) and after the loop exits. A monotone fixpoint re-parse
        // runs a second pass ONLY when an outer slot degrades to Dynamic
        // (homogeneous loops like `sum += i` / `p = Point {..}` finish in 1
        // pass with zero degradation).
        let start_cursor = self.cursor.pos();
        let start_symbols = self.symbols.clone();
        let start_slot_used = self.slot_used.clone();
        let start_libs = self.libs.clone();
        let start_local_alloc = self.local_alloc;
        let start_local_max = self.local_max;
        let start_source_map = self.emit.source_map.clone();
        let start_warnings_len = self.emit.warnings.len();
        let start_hygiene = self.hygiene;
        let start_splice_early = self.splice_ctx.as_ref().map(|c| c.borrow().early_count);

        let mut loop_entry_tys = self.slot_tys.clone();
        let max_passes = self.slots.len() + 2;
        for pass in 0..max_passes {
            self.slot_tys = loop_entry_tys.clone();
            // Same `{`-is-a-block arbitration as `if` (see parse_if_expr).
            let cond = self.with_cond_block_ctx(true, |s| s.parse_required_item(policy))?;
            cond.checkretval()?;
            let body = self
                .with_loop_scope(|s| Ok(crate::ir::boxed(s.parse_group_block(false, policy)?)))?;
            let joined = self.join_slot_tys(&loop_entry_tys, &self.slot_tys);
            if self.slot_tys_same_state(&loop_entry_tys, &joined) || pass + 1 == max_passes {
                self.slot_tys = joined;
                return Ok(push_double_box(Bytecode::IRWHILE, cond, body));
            }
            // Outer unannotated slot(s) degraded to Dynamic — rewind and
            // re-parse with the degraded entry types so the body sees Dynamic.
            loop_entry_tys = joined;
            self.cursor.set_pos(start_cursor);
            self.symbols = start_symbols.clone();
            self.slot_used = start_slot_used.clone();
            self.libs = start_libs.clone();
            self.local_alloc = start_local_alloc;
            self.local_max = start_local_max;
            self.emit.source_map = start_source_map.clone();
            self.emit.warnings.truncate(start_warnings_len);
            self.hygiene = start_hygiene;
            if let (Some(ctx), Some(cnt)) = (&self.splice_ctx, start_splice_early) {
                ctx.borrow_mut().early_count = cnt;
            }
        }
        unreachable!()
    }

    fn try_parse_postfix(
        &mut self,
        left: &mut Box<FitIR>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<bool> {
        match self.cursor.peek() {
            // §8.6 (pre-M2): `.field` chains the field-access suffix onto any
            // evaluated receiver (`l[0].x`, `(e).x`, `f(k).x`, and the tail of
            // `r.a.x`). Only a bare identifier's first dot goes through the
            // selector-call dispatch in `parse_identifier_expr`.
            Some(Token::Keyword(KwTy::Dot)) => {
                self.cursor.next()?;
                let receiver = std::mem::replace(left, push_empty());
                *left = self.parse_field_suffix(receiver)?;
                return Ok(true);
            }
            Some(Token::Partition('[')) => {
                // the struct base is closed — `p[0]` /
                // `q[0]` never reach the runtime keyed access; the escape is
                // the explicit `p as bytes` / `q as list`.
                match self.l1_of(left.as_ref()) {
                    crate::ir::L1Ty::Struct(_) => {
                        return Err(self.err_here(
                            "a struct value has no index access: the bytes base is closed — reach it explicitly with `p as bytes`, e.g. \
                             (p as bytes)[0]",
                        ));
                    }
                    crate::ir::L1Ty::RefStruct(_) => {
                        return Err(self.err_here(
                            "a reference-form struct has no index access: the list base is closed — reach it explicitly with `q as list`, e.g. \
                             (q as list)[0]",
                        ));
                    }
                    _ => {}
                }
                self.cursor.next()?;
                left.checkretval()?;
                let key = self.parse_required_item(policy)?;
                key.checkretval()?;
                self.cursor
                    .expect_partition(']', "item get statement format invalid")?;
                // exact map key check (`m[k]`
                // requires `S_k ≡ K`, zero implicit cast) and list index check.
                let recv_l1 = self.l1_of(left.as_ref());
                self.check_container_index_read(&recv_l1, key.as_ref(), "index access")?;
                let receiver = std::mem::replace(left, push_empty());
                *left = crate::ir::boxed(IRNodeDouble {
                    hrtv: true,
                    inst: Bytecode::ITEMGET,
                    subx: receiver,
                    suby: key,
                });
                return Ok(true);
            }
            Some(Token::Keyword(
                kw @ (KwTy::Assign | KwTy::AsgAdd | KwTy::AsgSub | KwTy::AsgMul | KwTy::AsgDiv),
            )) => {
                let token = Token::Keyword(*kw);
                self.cursor.next()?;
                let value = self.parse_required_item(policy)?;
                value.checkretval()?;
                *left = if let Some(name) = Self::assign_target_name(left.as_ref()) {
                    match token {
                        Token::Keyword(KwTy::Assign) => self.save_local(&name, value)?,
                        _ => self.assign_local(&name, value, token)?,
                    }
                } else if let Some(field) = Self::assign_field_target(left.as_ref()) {
                    // `p.x = v` / `p.x += v`: the target is a
                    // value-form struct field read — patch (fixed) or rebuild
                    // (varlen) on the slot, exact-width checked.
                    self.assign_field(field, value, token)?
                } else if let Some((receiver, index)) = Self::assign_item_target(left.as_ref()) {
                    // `l[i] = v` / `l[i][j] = v` / `l[i] += v`: the target is the
                    // ITEMGET built by the `[` postfix; locals above stay PUT/XOP.
                    // exact element/value check
                    // for typed `list<T>` / `map<K, V>` receivers, zero bytes.
                    let recv_l1 = self.l1_of(receiver.as_ref());
                    self.check_container_index_write(&recv_l1, value.as_ref(), &token)?;
                    match token {
                        Token::Keyword(KwTy::Assign) => {
                            Self::build_item_set_node(receiver, index, value)
                        }
                        _ => self.assign_item(receiver, index, value, token)?,
                    }
                } else {
                    return fail!("assign statement format invalid");
                };
                return Ok(true);
            }
            Some(Token::Keyword(KwTy::As)) => {
                self.cursor.next()?;
                left.checkretval()?;
                // `as ref <Name>`: reference-form decode.
                if matches!(self.cursor.peek(), Some(Token::Keyword(KwTy::Ref))) {
                    self.cursor.next()?;
                    let name_tok = self.cursor.next()?;
                    let Some(name) = name_tok.ident_text() else {
                        return Err(self.err_here(format!(
                            "expected a declared struct name after `as ref`, got {}",
                            crate::lang::token_desc(&name_tok)
                        )));
                    };
                    let Some(schema) = self.struct_schema(name) else {
                        return Err(self.err_here(format!(
                            "`as ref {name}`: '{name}' is not a declared struct in scope"
                        )));
                    };
                    let taken = std::mem::replace(left, push_empty());
                    let src_l1 = self.l1_of(taken.as_ref());
                    let node = self.build_ref_struct_decode(taken, schema, &src_l1)?;
                    *left = node;
                    return Ok(true);
                }
                let token = self.cursor.next()?;
                // `e as list<T>` /
                // `e as map<K, V>` compile-time container retyping (zero
                // bytecode, rejects impossible known sources such as scalars
                // or value-form structs); `e as tuple<...>` is rejected.
                if matches!(self.cursor.peek(), Some(Token::Operator(OpTy::LT)))
                    && let Token::Keyword(head @ (KwTy::List | KwTy::Map | KwTy::Tuple)) = token
                {
                    let target_l1 = self.parse_container_type_args(head)?;
                    let src_l1 = self.l1_of(left.as_ref());
                    let possible = match (&src_l1, &target_l1) {
                        (
                            crate::ir::L1Ty::Unknown
                            | crate::ir::L1Ty::Dynamic
                            | crate::ir::L1Ty::Opaque,
                            _,
                        ) => true,
                        (crate::ir::L1Ty::Scalar(ValueTy::Compo), _) => true,
                        (crate::ir::L1Ty::List(_), crate::ir::L1Ty::List(_)) => true,
                        (crate::ir::L1Ty::Map(_, _), crate::ir::L1Ty::Map(_, _)) => true,
                        (crate::ir::L1Ty::RefStruct(_), crate::ir::L1Ty::List(_)) => true,
                        _ => false,
                    };
                    if !possible {
                        return Err(self.err_here(format!(
                            "cannot cast `{}` to `{}` (impossible runtime conversion)",
                            l1_desc(&src_l1),
                            l1_desc(&target_l1)
                        )));
                    }
                    let node = std::mem::replace(left, push_empty());
                    *left = crate::ir::boxed(IRNodeTyped::new(true, node, target_l1));
                    return Ok(true);
                }
                // `q as list`: zero-instruction live Rc alias to
                // the backing list of a reference-form struct.
                if token == Token::Keyword(KwTy::List) {
                    match self.l1_of(left.as_ref()) {
                        crate::ir::L1Ty::RefStruct(_) => {
                            let node = std::mem::replace(left, push_empty());
                            *left = crate::ir::boxed(IRNodeTyped::new(
                                true,
                                node,
                                crate::ir::L1Ty::Scalar(ValueTy::Compo),
                            ));
                            return Ok(true);
                        }
                        crate::ir::L1Ty::Struct(s) => {
                            return Err(self.err_here(format!(
                                "cannot cast value-form struct '{}' to `list`: its backing \
                                 representation is `bytes`",
                                s.name
                            )));
                        }
                        _ => {
                            return fail!("<as> expression format invalid");
                        }
                    }
                }
                // Struct target: `b as Point` is a decode
                // (source guard + shape assert + address eager checks);
                // `q as Point` freezes a reference-form struct;
                // `p as bytes` on a struct source is the zero-instruction
                // identity erasure; a same-name re-attach is free.
                if let Some(name) = token.ident_text()
                    && let Some(schema) = self.struct_schema(name)
                {
                    let taken = std::mem::replace(left, push_empty());
                    let src_l1 = self.l1_of(taken.as_ref());
                    let (node, _l1) = self.build_struct_conversion(taken, schema, &src_l1)?;
                    *left = node;
                    return Ok(true);
                }
                let Some(target_ty) = Self::parse_scalar_value_ty(&token) else {
                    return fail!("<as> expression format invalid");
                };
                // `p as bytes` on a value-form struct is the
                // zero-instruction identity erasure; `q as bytes` on a ref struct
                // freezes it to framed bytes.
                if target_ty == ValueTy::Bytes {
                    let src = self.l1_of(left);
                    if let L1Ty::Struct(schema) | L1Ty::RefStruct(schema) = &src {
                        let node = std::mem::replace(left, push_empty());
                        *left = self.plan_guard(
                            node,
                            L1Ty::Struct(schema.clone()),
                            GuardSite::Erase,
                            AsDecodeStrength::Retype,
                            self.value_decode_source(&src),
                        )?;
                        return Ok(true);
                    }
                }
                Self::check_literal_as_cast(left.as_ref(), target_ty, policy)
                    .map_err(|e| self.err_here(e.to_string()))?;
                // The explicit cast node must survive even when the literal's
                // natural width already matches the target: `1 as u8` and
                // `1u8` are the same program and must serialize identically,
                // and the decompiled `N as u8` text must recompile to the
                // same IR. Only an existing cast to the SAME target collapses
                // (`(Nu8) as u8`), so casts never nest. Types without a cast
                // instruction (address, bool) always take the CTO path.
                let already_cast_to_target = match Self::target_cast_inst(target_ty) {
                    Some(want) => Self::literal_cast_inst(left.as_ref()) == Some(want),
                    None => false,
                };
                if !already_cast_to_target {
                    let node = std::mem::replace(left, push_empty());
                    *left = Self::build_cast_node(node, target_ty);
                }
                return Ok(true);
            }
            Some(Token::Keyword(KwTy::Is)) => {
                self.cursor.next()?;
                left.checkretval()?;
                let mut is_not = false;
                let mut token = self.cursor.next()?;
                if token == Token::Keyword(KwTy::Not) {
                    is_not = true;
                    token = self.cursor.next()?;
                }
                let source = std::mem::replace(left, push_empty());
                // `is` checks runtime tags only
                // (`TLIST` / `TMAP`); generic `is list<T>` / `is map<K, V>` /
                // `is tuple<...>` cannot be tested at runtime.
                if matches!(self.cursor.peek(), Some(Token::Operator(OpTy::LT)))
                    && matches!(token, Token::Keyword(KwTy::List | KwTy::Map | KwTy::Tuple))
                {
                    let kw_name = crate::lang::token_desc(&token);
                    return Err(self.err_here(format!(
                        "`is` does not support parameterized container type {kw_name}<...> \
                         (container element types are compile-time only with \
                         no runtime tag); write plain `is list` or `is map` instead"
                    )));
                }
                let mut node = match &token {
                    Token::Keyword(KwTy::List) => push_single(Bytecode::TLIST, source),
                    Token::Keyword(KwTy::Map) => push_single(Bytecode::TMAP, source),
                    Token::Keyword(KwTy::Ref) => {
                        let name = self
                            .cursor
                            .next()
                            .ok()
                            .and_then(|t| t.ident_text().map(|s| s.to_string()))
                            .unwrap_or_else(|| "<Struct>".to_string());
                        return Err(self.err_here(format!(
                            "`is` does not support reference-form struct type 'ref {name}' \
                             (the reference form's identity is erasable); \
                             decode with `as ref {name}` instead and let the shape assertion \
                             fail loudly"
                        )));
                    }
                    Token::Identifier(name) | Token::RawIdentifier(name) => {
                        // `e is <Struct>` is a compile error —
                        // the value form carries no runtime type label and the
                        // reference form's identity is erasable; there is no
                        // runtime `is` judgement to make.
                        if self.struct_schema(name).is_some() {
                            return Err(self.err_here(format!(
                                "'{name}' is a struct: `is` does not support struct types \
                                 (the value form has no runtime type tag and \
                                 the reference form's identity is erasable); decode with \
                                 `as {name}` instead and let the shape assertion fail loudly"
                            )));
                        }
                        let Ok(ty) = ValueTy::from_name(name) else {
                            return fail!("<is> expression format invalid");
                        };
                        Self::build_is_node(source, ty)
                    }
                    _ => {
                        let Some(ty) = Self::parse_scalar_value_ty(&token).or_else(|| {
                            maybe!(token == Token::Keyword(KwTy::Nil), Some(ValueTy::Nil), None)
                        }) else {
                            return fail!("<is> expression format invalid");
                        };
                        Self::build_is_node(source, ty)
                    }
                };
                if is_not {
                    node = push_single(Bytecode::NOT, node);
                }
                *left = node;
                return Ok(true);
            }
            _ => {}
        }
        Ok(false)
    }

    fn peek_binary_operator(&self) -> Option<OpTy> {
        match self.cursor.peek() {
            Some(Token::Operator(op)) if *op != OpTy::NOT => Some(*op),
            Some(Token::Keyword(KwTy::And)) => Some(OpTy::AND),
            Some(Token::Keyword(KwTy::Or)) => Some(OpTy::OR),
            _ => None,
        }
    }

    fn assign_target_name(node: &FitIR) -> Option<String> {
        if let Some(ir) = node.as_param1() {
            return Some(ir.as_text().clone());
        }
        node.as_leaf().map(|ir| ir.as_text().clone())
    }

    /// A value-form struct field read as an assignment target (`p.x = v`):
    /// recognized by the [`IRNodeFieldRead`] wrapper the field access built.
    fn assign_field_target(node: &FitIR) -> Option<IRNodeFieldRead> {
        node.as_field_read().cloned()
    }

    /// `l[i] = v` (and `l[i][j] = v`, `b[i] = v`, `m[k] = v`): the assignment
    /// target is the ITEMGET built by the `[` postfix. `l[i] = v` and
    /// `item_set(l, i, v)` compile to the same ITEMSET. An existing map key is
    /// overwritten in place; `b[i] = v` is also ITEMSET (a bytes receiver fails
    /// at runtime with CompoOpNotMatch, not at parse time). Returns the
    /// receiver and index — the whole `l[i]` tree is replaced, so each is
    /// evaluated exactly once.
    fn assign_item_target(node: &FitIR) -> Option<(Box<FitIR>, Box<FitIR>)> {
        let get = node.as_double()?;
        if get.inst != Bytecode::ITEMGET {
            return None;
        }
        Some((get.subx.clone(), get.suby.clone()))
    }

    /// ITEMSET(receiver, index, value): container on the stack bottom, index
    /// and value above it; the container stays on the stack (statement
    /// contexts POP it).
    fn build_item_set_node(
        receiver: Box<FitIR>,
        index: Box<FitIR>,
        value: Box<FitIR>,
    ) -> Box<FitIR> {
        crate::ir::boxed(IRNodeTriple {
            hrtv: true,
            inst: Bytecode::ITEMSET,
            subx: receiver,
            suby: index,
            subz: value,
        })
    }

    /// `l[i] += v` & co — no new opcode and no hidden locals. The lowering is
    /// stack-only, RHS-first (matching C++17/Rust and the local `XOP` path),
    /// and a statement: like the local `x += v` (`XOP`/`PUT` leave no value),
    /// it yields nothing, so `return l[i] += v` is a compile error.
    ///
    /// ```text
    /// value            [v]                  rhs is evaluated first
    /// receiver         [v,r]
    /// index            [v,r,i]
    /// DUPN 2           [v,r,i,r,i]
    /// ITEMGET          [v,r,i,item]         element read only after the rhs
    /// ROLL 3           [r,i,item,v]         rolls the rhs to the top
    /// <ADD/SUB/MUL/DIV> [r,i,result]
    /// ITEMSET          [container]          writes back in place
    /// POP              []                   discard the container; statement
    /// ```
    ///
    /// Each child subtree appears exactly once in the IR (one evaluation of
    /// each child). Receiver and index are duplicated on the runtime stack via
    /// `DUPN`, not re-evaluated. The trailing `POP` discards the container the
    /// `ITEMSET` write leaves, so the whole form has no return value; the raw
    /// fragment's `hasretval=false` is honest because this explicit successor
    /// drops its result. Plain `l[i] = v` / `item_set(...)` still return the
    /// receiver container (F10) — only the compound form is a statement. The
    /// arithmetic reuses the interpreter's ADD/XOP path: mixed uint widths
    /// widen to the common width and succeed; non-uint operands fail with
    /// `CastFail` 501; same-width overflow fails with `Arithmetic` 521. The
    /// parser does not pre-restrict operand types.
    fn assign_item(
        &mut self,
        receiver: Box<FitIR>,
        index: Box<FitIR>,
        value: Box<FitIR>,
        op: Token,
    ) -> Ret<Box<FitIR>> {
        Ok(boxed(Compound {
            op: Self::compound_op(op)?.bytecode(),
            kind: CompoundKind::Item {
                value,
                receiver,
                index,
            },
        }))
    }

    fn parse_scalar_value_ty(token: &Token) -> Option<ValueTy> {
        match token {
            Token::Keyword(KwTy::Bool) => Some(ValueTy::Bool),
            Token::Keyword(KwTy::U8) => Some(ValueTy::U8),
            Token::Keyword(KwTy::U16) => Some(ValueTy::U16),
            Token::Keyword(KwTy::U32) => Some(ValueTy::U32),
            Token::Keyword(KwTy::U64) => Some(ValueTy::U64),
            Token::Keyword(KwTy::U128) => Some(ValueTy::U128),
            Token::Keyword(KwTy::Bytes) => Some(ValueTy::Bytes),
            Token::Keyword(KwTy::Address) => Some(ValueTy::Address),
            _ => None,
        }
    }

    // =====================================================================
    // value-form struct construction, field access,
    // field assignment and decode guards. Every lowering is composed from
    // the existing opcodes per the downgrade table (D-S13 minimum),
    // with hand-written-equivalent byte pins in the tests.
    // =====================================================================

    /// `Point { x: e1, y: e2 }`: all fields required, none extra,
    /// assembled in LAYOUT order (fixed fields in declaration order first,
    /// then the varlen fields in declaration order), each field cast
    /// into its declared type (numeric construction = the same-cluster cast
    /// domain; nested struct fields ride cast-free — the inner construction
    /// already produced the exact-width bytes, S8).
    ///
    /// Lowering: N≥1 fixed fields → per-field `cast(field_ty)` then
    /// `PU8 N; PACKLIST; ITEMCAT` (N=1 collapses to `*e*; cast; CBYTES`);
    /// each varlen field adds `cast(bytes)` + the D-S18 frame segment
    /// `DUP; SIZE; CU8; SWAP; CAT` (the `CU8` is the >255 length guard).
    fn parse_struct_construction(
        &mut self,
        schema: std::rc::Rc<StructSchema>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        // Cursor sits on `{`. Field names are compile-time names (P-key);
        // values are plain expressions.
        self.cursor
            .expect_partition('{', "struct construction format invalid")?;
        let mut given: Vec<(String, Box<FitIR>)> = Vec::new();
        loop {
            self.cursor.skip_soft_separators();
            match self.cursor.peek() {
                Some(Token::Partition('}')) => {
                    self.cursor.next()?;
                    break;
                }
                None => return fail!("struct construction format invalid: missing '}}'"),
                _ => {}
            }
            let fname = self.expect_ident_name("struct field name")?;
            self.cursor.expect_keyword(
                KwTy::Colon,
                "struct construction format invalid (expected `field: value`)",
            )?;
            let value = self.parse_required_item(policy)?;
            value.checkretval()?;
            given.push((fname, value));
            // Soft separators carry no count semantics; a missing comma
            // surfaces as the next field-name/`}` shape error.
            self.cursor.skip_soft_separators();
        }

        // All fields required, none extra.
        if given.len() != schema.fields.len() {
            let missing: Vec<&str> = schema
                .fields
                .iter()
                .filter(|f| !given.iter().any(|(n, _)| n == &f.name))
                .map(|f| f.name.as_str())
                .collect();
            let extra: Vec<&String> = given
                .iter()
                .filter(|(n, _)| !schema.fields.iter().any(|f| &f.name == n))
                .map(|(n, _)| n)
                .collect();
            return Err(self.err_here(format!(
                "struct '{}' construction needs exactly its {} declared field(s); missing: \
                 [{}], unknown: [{}]",
                schema.name,
                schema.fields.len(),
                missing.join(", "),
                extra
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )));
        }
        for f in &schema.fields {
            if given.iter().filter(|(n, _)| n == &f.name).count() > 1 {
                return Err(self.err_here(format!(
                    "duplicate field '{}' in struct '{}' construction",
                    f.name, schema.name
                )));
            }
        }

        let mut fields = Vec::with_capacity(schema.fields.len());
        for f in &schema.fields {
            let pos = given
                .iter()
                .position(|(n, _)| n == &f.name)
                .expect("fields checked");
            let (_, value) = given.swap_remove(pos);
            match &f.ty {
                crate::ir::StructFieldTy::Scalar(ValueTy::Bytes) => fields.push(value),
                crate::ir::StructFieldTy::Scalar(scalar) => {
                    fields.push(self.construction_field_cast(&f.name, *scalar, value)?);
                }
                crate::ir::StructFieldTy::Nested(inner) => {
                    // Nested value-form field: the inner construction already
                    // produced the exact-width bytes — cast-free.
                    let l1 = self.l1_of(value.as_ref());
                    match l1.struct_name() {
                        Some(n) if n == inner => {
                            fields.push(value);
                        }
                        Some(n) => {
                            return Err(self.err_here(format!(
                                "field '{}' of struct '{}': nested struct is '{}' but the \
                                 value is '{}' — same-layout different-name structs are not \
                                 interchangeable (nominal typing)",
                                f.name, schema.name, inner, n
                            )));
                        }
                        None => {
                            return Err(self.err_here(format!(
                                "field '{}' of struct '{}': the nested struct value must be a \\
                                 known '{}' construction; hint: construct it with \\
                                 {} {{ .. }}",
                                f.name, schema.name, inner, inner
                            )));
                        }
                    }
                }
            }
        }

        Ok(crate::ir::boxed(IRNodeTyped::construction(
            L1Ty::Struct(schema),
            fields,
            self.structs.guard_level.b2_assembly(),
        )))
    }

    /// One construction field's same-cluster cast: the value
    /// must be known and inside the numeric-construction domain; the cast
    /// node comes from the existing `as` machinery (zero surprises).
    fn construction_field_cast(
        &self,
        fname: &str,
        field_ty: ValueTy,
        value: Box<FitIR>,
    ) -> Ret<Box<FitIR>> {
        let l1 = self.l1_of(value.as_ref());
        let Some(src) = l1.scalar() else {
            return Err(self.err_here(format!(
                "field '{fname}': the value's type is not known at compile time — a struct \
                 construction needs a known same-cluster value; hint: cast it \\
                 explicitly, e.g. `as {}`",
                field_ty.name()
            )));
        };
        if !ContainerElemTy::is_valid_elem_scalar(field_ty) || !src.can_cast_param_to(field_ty) {
            return Err(self.err_here(format!(
                "field '{fname}': '{}' is outside the same-cluster construction domain for \\
                 '{}' (no cross-cluster casts like bool→uint); \\
                 hint: write the literal in the field's width or cast with `as {}`",
                src.name(),
                field_ty.name(),
                field_ty.name()
            )));
        }
        // MIN R1: this cast is compiler-auto inserted (no `as`
        // in the user's source here), and `src` came from the strict L1
        // derivation chain — same type is a proven identity, zero
        // instructions; cross-width / Bytes↔Address keeps the full cast.
        Ok(Self::build_cast_node_auto(value, src, field_ty))
    }

    /// Reference-form struct construction `ref Name { f: v, .. }` (plan
    /// §8.2/§8.10): evaluates fields in declaration order, applies same-cluster
    /// `cast(field_ty)` per scalar field (nested value-form `Inner` stays a
    /// single scalar `bytes`), then `PU8 N; PACKLIST`.
    fn parse_ref_struct_literal(
        &mut self,
        name: String,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Box<FitIR>> {
        let Some(schema) = self.struct_schema(&name) else {
            return Err(self.err_here(format!(
                "'{name}' is not a declared struct in scope: `ref {name} {{ .. }}` never \
                 falls back to a map literal"
            )));
        };
        self.cursor
            .expect_partition('{', "ref struct construction format invalid")?;
        let mut given: Vec<(String, Box<FitIR>)> = Vec::new();
        loop {
            self.cursor.skip_soft_separators();
            if self.cursor.eat_partition('}') {
                break;
            }
            let fname = match self.cursor.next()? {
                Token::Identifier(n) | Token::RawIdentifier(n) => n,
                other => {
                    return Err(self.err_here(format!(
                        "expected field name in `ref {}` construction, got {}",
                        schema.name,
                        crate::lang::token_desc(&other)
                    )));
                }
            };
            self.cursor.expect_keyword(
                KwTy::Colon,
                "ref struct construction format invalid (expected `field: value`)",
            )?;
            let value = self.parse_required_item(policy)?;
            value.checkretval()?;
            given.push((fname, value));
            self.cursor.skip_soft_separators();
        }
        if given.len() != schema.fields.len() {
            let missing: Vec<&str> = schema
                .fields
                .iter()
                .filter(|f| !given.iter().any(|(n, _)| n == &f.name))
                .map(|f| f.name.as_str())
                .collect();
            let extra: Vec<&String> = given
                .iter()
                .filter(|(n, _)| !schema.fields.iter().any(|f| &f.name == n))
                .map(|(n, _)| n)
                .collect();
            return Err(self.err_here(format!(
                "struct '{}' construction needs exactly its {} declared field(s); missing: \
                 [{}], unknown: [{}]",
                schema.name,
                schema.fields.len(),
                missing.join(", "),
                extra
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )));
        }
        for f in &schema.fields {
            if given.iter().filter(|(n, _)| n == &f.name).count() > 1 {
                return Err(self.err_here(format!(
                    "duplicate field '{}' in `ref {}` construction",
                    f.name, schema.name
                )));
            }
        }
        let mut subs = Vec::with_capacity(schema.fields.len());
        for f in &schema.fields {
            let pos = given
                .iter()
                .position(|(n, _)| n == &f.name)
                .expect("fields checked");
            let (_, value) = given.swap_remove(pos);
            match &f.ty {
                crate::ir::StructFieldTy::Scalar(scalar) => {
                    subs.push(self.construction_field_cast(&f.name, *scalar, value)?);
                }
                crate::ir::StructFieldTy::Nested(inner) => {
                    let l1 = self.l1_of(value.as_ref());
                    match l1.struct_name() {
                        Some(n) if n == inner => subs.push(value),
                        Some(other) => {
                            return Err(self.err_here(format!(
                                "field '{}': expected value-form struct '{}', got '{}' \
                                 (nominal struct identity)",
                                f.name, inner, other
                            )));
                        }
                        None if l1.is_known() => {
                            return Err(self.err_here(format!(
                                "field '{}': expected value-form struct '{}', got '{}'",
                                f.name,
                                inner,
                                l1_desc(&l1)
                            )));
                        }
                        None => subs.push(value),
                    }
                }
            }
        }
        Ok(crate::ir::boxed(IRNodeTyped::construction(
            L1Ty::RefStruct(schema),
            subs,
            false,
        )))
    }

    /// One `.field` link on a reference-form struct receiver (`q: ref Point`):
    /// `GET q; PU8 i; ITEMGET`.
    fn ref_struct_field_read(
        &mut self,
        left: Box<FitIR>,
        schema: std::rc::Rc<StructSchema>,
        name: String,
    ) -> Ret<Box<FitIR>> {
        let idx = schema.field_index(&name).ok_or_else(|| {
            self.err_here(format!(
                "no field '{name}' on ref struct '{}' (fields: {})",
                schema.name,
                schema
                    .fields
                    .iter()
                    .map(|f| f.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
        })?;
        let field = &schema.fields[idx];
        let (leaf, l1) = match &field.ty {
            crate::ir::StructFieldTy::Scalar(vt) => (*vt, crate::ir::L1Ty::Scalar(*vt)),
            crate::ir::StructFieldTy::Nested(inner_name) => {
                let inner_schema = schema
                    .nested_field(&name)
                    .map(|n| n.schema.clone())
                    .or_else(|| self.struct_schema(inner_name))
                    .ok_or_else(|| {
                        self.err_here(format!("unknown nested struct '{inner_name}'"))
                    })?;
                (ValueTy::Bytes, crate::ir::L1Ty::Struct(inner_schema))
            }
        };
        let read: Box<FitIR> = crate::ir::boxed(IRNodeDouble {
            hrtv: true,
            inst: Bytecode::ITEMGET,
            subx: left.clone(),
            suby: push_num(idx as u128),
        });
        // C10/D14-a: the schema caps a struct at `MAX_STRUCT_FIELDS`
        // (128) fields, so a reference-form slot index always fits `u8` — the
        // `as u8` below can no longer silently truncate. Emission unchanged.
        debug_assert!(
            idx <= u8::MAX as usize,
            "ref field index {idx} exceeds u8: the schema field-count gate should have \
             rejected the declaration"
        );
        Ok(crate::ir::boxed(IRNodeFieldRead {
            span: self.cursor.consumed_name_span(&name),
            path: vec![name],
            read,
            base: left,
            off: 0,
            len: 0,
            leaf,
            is_var: false,
            base_kind: crate::ir::FieldBaseKind::RefItem(idx as u8),
            l1,
        }))
    }

    /// One `.field` link on a struct-typed receiver: fixed leaves
    /// read at the flattened offset (D-S17 3/4/5-instruction forms), nested
    /// hops flatten onto the same base, varlen fields walk the prefix chain.
    fn struct_field_read(
        &mut self,
        left: Box<FitIR>,
        schema: std::rc::Rc<StructSchema>,
        name: String,
    ) -> Ret<Box<FitIR>> {
        // Layout offsets alone cannot recover the source path after flattening.
        let mut path = left
            .as_field_read()
            .map_or_else(Vec::new, |f| f.path.clone());
        path.push(name.clone());
        // Nested-hop flattening (nested value read): when the receiver is
        // itself a nested-struct read, the new leaf composes onto the SAME
        // base at the summed offset — single CUT/BUFSET at the leaf.
        // For `q.a.x` where `q` is `ref Rect`, `left` is `RefItem(ref_idx)` or
        // `RefNested { ref_idx }`: the read receiver is `ITEMGET(q, ref_idx)`
        // and write-back stays `RefNested { ref_idx }` with `base = q`.
        let (base_off, read_recv, write_base, base_kind) = match left.as_field_read() {
            Some(f) => match f.base_kind {
                crate::ir::FieldBaseKind::RefItem(ref_idx) => (
                    0usize,
                    f.read.clone(),
                    f.base.clone(),
                    crate::ir::FieldBaseKind::RefNested { ref_idx },
                ),
                crate::ir::FieldBaseKind::RefNested { ref_idx } => (
                    f.off as usize,
                    crate::ir::boxed(IRNodeDouble {
                        hrtv: true,
                        inst: Bytecode::ITEMGET,
                        subx: f.base.clone(),
                        suby: push_num(ref_idx as u128),
                    }) as Box<FitIR>,
                    f.base.clone(),
                    crate::ir::FieldBaseKind::RefNested { ref_idx },
                ),
                _ => {
                    let b = f.base.clone();
                    let k = Self::field_base_kind(b.as_ref());
                    (f.off as usize, b.clone(), b, k)
                }
            },
            None => {
                let b = left.clone();
                let k = Self::field_base_kind(b.as_ref());
                (0usize, b.clone(), b, k)
            }
        };
        let target = schema.lookup_path(&[name.clone()]).ok_or_else(|| {
            self.err_here(format!(
                "no field '{name}' on struct '{}' (fields: {})",
                schema.name,
                schema
                    .fields
                    .iter()
                    .map(|f| f.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
        })?;
        let base = read_recv;
        match target {
            crate::ir::PathTarget::Leaf(leaf) => {
                let off = (base_off + leaf.offset) as u16;
                let len = leaf.size as u16;
                let read: Box<FitIR> = match leaf.ty {
                    // D-S17 u8: `recv; PU8 ost; BYTE` (3 instructions).
                    ValueTy::U8 => crate::ir::boxed(IRNodeDouble {
                        hrtv: true,
                        inst: Bytecode::BYTE,
                        subx: base.clone(),
                        suby: push_num(off as u128),
                    }),
                    // D-S17 bool: `...; BYTE; CTO Bool` (4).
                    ValueTy::Bool => push_single_p1_hr(
                        true,
                        Bytecode::CTO,
                        ValueTy::Bool as u8,
                        crate::ir::boxed(IRNodeDouble {
                            hrtv: true,
                            inst: Bytecode::BYTE,
                            subx: base.clone(),
                            suby: push_num(off as u128),
                        }),
                    ),
                    // D-S17 other fixed: `recv; PU8 ost; PU8 len; CUT; cast` (5).
                    _ => Self::build_cast_node(
                        crate::ir::boxed(IRNodeTriple {
                            hrtv: true,
                            inst: Bytecode::CUT,
                            subx: base.clone(),
                            suby: push_num(off as u128),
                            subz: push_num(len as u128),
                        }),
                        leaf.ty,
                    ),
                };
                Ok(crate::ir::boxed(IRNodeFieldRead {
                    span: self.cursor.consumed_name_span(&name),
                    path,
                    read,
                    base: write_base,
                    off,
                    len,
                    leaf: leaf.ty,
                    is_var: false,
                    base_kind,
                    l1: crate::ir::L1Ty::Scalar(leaf.ty),
                }))
            }
            crate::ir::PathTarget::Nested(nested) => {
                let off = (base_off + nested.offset) as u16;
                let read = crate::ir::boxed(IRNodeTriple {
                    hrtv: true,
                    inst: Bytecode::CUT,
                    subx: base.clone(),
                    suby: push_num(off as u128),
                    subz: push_num(nested.size as u128),
                });
                Ok(crate::ir::boxed(IRNodeFieldRead {
                    span: self.cursor.consumed_name_span(&name),
                    path,
                    read,
                    base,
                    off,
                    len: nested.size as u16,
                    leaf: ValueTy::Bytes,
                    is_var: false,
                    base_kind,
                    l1: crate::ir::L1Ty::Struct(nested.schema),
                }))
            }
            crate::ir::PathTarget::VarField { var_index } => {
                let read = self.build_var_field_read(base.clone(), &schema, var_index)?;
                // Varlen metadata rides off/len: `off` = var_index (prefix
                // walk depth), `len` = the fixed head width (the write's
                // static cursor seed).
                let head = match &schema.layout {
                    StructLayout::Varlen { head, .. } => *head as u16,
                    _ => 0,
                };
                Ok(crate::ir::boxed(IRNodeFieldRead {
                    span: self.cursor.consumed_name_span(&name),
                    path,
                    read,
                    base,
                    off: var_index as u16,
                    len: head,
                    leaf: ValueTy::Bytes,
                    is_var: true,
                    base_kind,
                    l1: crate::ir::L1Ty::Scalar(ValueTy::Bytes),
                }))
            }
        }
    }

    /// Varlen field read (value-form varlen field read, V4 prefix chain): the
    /// dynamic offset crosses `var_index` len8 frames before the field. The
    /// walk keeps its cursor in a compiler temp slot; the receiver is
    /// evaluated once (`DUP; PUT buf`). The `CBYTES` tail is the field's
    /// `cast(bytes)` (identity on the slice, kept per the 5-instruction
    /// fixed-leaf shape).
    fn build_var_field_read(
        &mut self,
        base: Box<FitIR>,
        schema: &StructSchema,
        var_index: usize,
    ) -> Ret<Box<FitIR>> {
        let StructLayout::Varlen { head, .. } = &schema.layout else {
            return fail!("internal: varlen field read on a fixed schema");
        };
        let plan = FrameRead {
            base,
            head: *head as u16,
            index: var_index as u16,
        };
        self.plan_typed(TypedOp::FrameRead(plan), Some(L1Ty::Scalar(ValueTy::Bytes)))
    }

    /// Field assignment: plain `p.x = v` patches the slot's
    /// own buffer (`GET; PU8 ost; *v*; BUFSET; PUT`, exact-width by D3);
    /// varlen fields rebuild the whole buffer; compound `p.x += v` follows
    /// D-S16 (RHS first) with the D-S17 read in place.
    fn assign_field(
        &mut self,
        field: IRNodeFieldRead,
        value: Box<FitIR>,
        op: Token,
    ) -> Ret<Box<FitIR>> {
        // Exact-width check: a known RHS must be exactly the
        // field's type. Unknown/Dynamic RHS stays a runtime matter in M2
        // (the L1 sideband does not model every producer; M3's pinned layer
        // owns the full contract).
        let value_l1 = self.l1_of(value.as_ref());
        let field_l1 = field.l1.clone();
        if op == Token::Keyword(KwTy::Assign)
            && value_l1.is_known()
            && !value_l1.exact_eq(&field_l1)
        {
            return Err(self.err_here(format!(
                "field write must match the field's type exactly: the field \
                 is '{}' but the value is '{}'; hint: write the literal in the field's width \
                 (e.g. 9{}) or cast with `as {}`",
                l1_desc(&field_l1),
                l1_desc(&value_l1),
                width_hint(&field_l1),
                l1_desc(&field_l1)
            )));
        }
        // Reference-form direct field write (`q.x = v` / `q.x += v`) and
        // nested value-form field write inside a ref (`q.a.x = v` / `q.a.x += v`).
        let place = match field.base_kind {
            FieldBaseKind::Slot(slot) => FieldPlace::Slot(slot),
            FieldBaseKind::RefItem(index) | FieldBaseKind::RefNested { ref_idx: index } => {
                FieldPlace::Reference {
                    receiver: field.base,
                    index,
                    nested: matches!(field.base_kind, FieldBaseKind::RefNested { .. }),
                }
            }
            FieldBaseKind::ItemGet => {
                let Some((receiver, index)) = Self::assign_item_target(&field.base) else {
                    return fail!("field assignment needs a variable or container item receiver");
                };
                FieldPlace::Item { receiver, index }
            }
            FieldBaseKind::Opaque => {
                return fail!(
                    "field assignment needs a variable receiver: a temporary struct value has \
                     no storage to write back into (assign through a `var` slot)"
                );
            }
        };
        let operator = match op {
            Token::Keyword(KwTy::Assign) => None,
            op => Some(Self::compound_op(op)?),
        };
        if let Some(inst) = operator {
            if field.is_var {
                if matches!(place, FieldPlace::Item { .. }) {
                    return fail!(
                        "compound assignment on a variable-length (`bytes`) struct field is \
                         not a numeric operation"
                    );
                }
                return fail!(
                    "compound assignment on a variable-length (`bytes`) struct field is not a \
                     numeric operation: `+=` on bytes has no arithmetic meaning (\
                     concat is `++` on `(t.name as bytes)` after a whole-buffer rebuild)"
                );
            }
            if !field.leaf.is_uint() {
                return fail!(
                    "compound assignment needs a uint field: '{}' fields have no arithmetic",
                    field.leaf.name()
                );
            }
            if let Some(vsrc) = value_l1.scalar()
                && let Some(common) = uint::common_type(field.leaf, vsrc)
                && common != field.leaf
            {
                return Err(self.err_here(format!(
                    "compound field write must keep the field's exact width: \
                     {} {} {} widens to {}, which is not {}",
                    l1_desc(&field_l1),
                    inst.symbol(),
                    vsrc.name(),
                    common.name(),
                    field.leaf.name()
                )));
            }
        }
        let plan = FieldWrite {
            place,
            span: field.span,
            path: field.path,
            off: field.off,
            len: field.len,
            variable: field.is_var,
            leaf: field.leaf,
            operator,
            value,
        };
        self.plan_typed(TypedOp::FieldWrite(plan), None)
    }

    fn plan_typed(&mut self, op: TypedOp, result: Option<L1Ty>) -> Ret<Box<FitIR>> {
        let start = self.local_alloc;
        for _ in 0..op.temporaries() {
            self.alloc_temp_slot()?;
        }
        Ok(boxed(IRNodeTyped {
            hrtv: result.is_some(),
            l1: result.unwrap_or(L1Ty::Unknown),
            node: TypedOperand::new(op, start..self.local_alloc),
        }))
    }

    /// The frame size must be known before ALLOC. Reserve in source order,
    /// but leave the guard and its operands intact until backend lowering.
    pub(super) fn plan_guard(
        &mut self,
        value: Box<FitIR>,
        target: L1Ty,
        site: GuardSite,
        strength: AsDecodeStrength,
        source: DecodeSource,
    ) -> Ret<Box<FitIR>> {
        if !matches!(
            target,
            L1Ty::Struct(_) | L1Ty::RefStruct(_) | L1Ty::List(_) | L1Ty::Map(_, _)
        ) {
            return Err(self.err_here("internal: guard target must be a struct or typed container"));
        }
        let plan = GuardPlan {
            value,
            target,
            site,
            strength,
            source,
        };
        let result = match site {
            GuardSite::Entry => None,
            GuardSite::Erase => Some(L1Ty::Scalar(ValueTy::Bytes)),
            _ => Some(plan.target.clone()),
        };
        self.plan_typed(TypedOp::Guard(plan), result)
    }

    /// `l as ref Point`: same-name `ref Point` is a
    /// zero-instruction identity; value-form struct is rejected; any other
    /// source runs the full reference decode guard.
    fn build_ref_struct_decode(
        &mut self,
        left: Box<FitIR>,
        schema: std::rc::Rc<StructSchema>,
        src_l1: &crate::ir::L1Ty,
    ) -> Ret<Box<FitIR>> {
        if let crate::ir::L1Ty::RefStruct(src) = src_l1
            && src.name == schema.name
        {
            return Ok(left);
        }
        if let crate::ir::L1Ty::Struct(src) = src_l1 {
            return Err(self.err_here(format!(
                "cannot decode value-form struct '{}' directly as `ref {}`: a value-form \
                 struct is `bytes`, not a `list`",
                src.name, schema.name
            )));
        }
        self.plan_guard(
            left,
            L1Ty::RefStruct(schema),
            GuardSite::Cast,
            self.structs.guard_level.as_decode(),
            DecodeSource::Known,
        )
    }

    fn build_struct_conversion(
        &mut self,
        left: Box<FitIR>,
        schema: std::rc::Rc<StructSchema>,
        src_l1: &crate::ir::L1Ty,
    ) -> Ret<(Box<FitIR>, crate::ir::L1Ty)> {
        // Same nominal name, same form: identity re-attach, zero bytes (S6).
        if let crate::ir::L1Ty::Struct(src) = src_l1
            && src.name == schema.name
        {
            return Ok((left, crate::ir::L1Ty::Struct(schema)));
        }
        // `q as Point` on a reference-form struct freezes it to the value form.
        if let crate::ir::L1Ty::RefStruct(src) = src_l1 {
            if src.name != schema.name {
                return Err(self.err_here(format!(
                    "cannot freeze 'ref {}' directly as '{}': nominal struct mismatch \
                     (freeze with `q as bytes` first if reinterpreting)",
                    src.name, schema.name
                )));
            }
        }
        let l1 = L1Ty::Struct(schema);
        let source = self.value_decode_source(src_l1);
        let strength = if matches!(source, DecodeSource::Freeze { .. }) {
            AsDecodeStrength::Retype
        } else {
            self.structs.guard_level.as_decode()
        };
        let value = self.plan_guard(left, l1.clone(), GuardSite::Cast, strength, source)?;
        Ok((value, l1))
    }

    fn value_decode_source(&self, src: &L1Ty) -> DecodeSource {
        match src {
            L1Ty::RefStruct(_) => DecodeSource::Freeze {
                check_size: self.structs.guard_level.b2_assembly(),
            },
            L1Ty::Struct(_) | L1Ty::Scalar(ValueTy::Bytes) => DecodeSource::Known,
            _ => DecodeSource::CheckBytes,
        }
    }

    /// Exit boundary guard (plan §3.4/§8.4; C4/C5-5, registration
    /// rows C②/C③④/C⑤/C⑦). The exit boundary exists ONLY on framed edges:
    /// L2 arms `external` exits (the contract boundary — unconditional both
    /// ways), L3 arms the whole framed table (insurance tier), and L0/L1
    /// plus instance-internal L2 bodies have NO exit guard at all (state
    /// isolation — the caller executes inside the same instance; ruling
    /// II-2). Armed exits are UNCONDITIONAL: the "provable source = zero
    /// instructions" narrowing does not apply at the boundary (C5-5, MIN
    /// policy-bit exemption; C12-R4 voids the narrowing). Spliced bodies
    /// never reach here (splice golden rule — IRNodeSpliceRet returns
    /// upstream).
    ///
    /// the COMPILE-TIME checks (cross-nominal struct, value/ref form
    /// distinctness, same-cluster scalar return, container exact match) run
    /// BEFORE the arming decision — at every guard level, on every function
    /// kind, always zero bytes. The arming decision (`exit_guard_arming`)
    /// now decides ONLY whether the RUNTIME guard bytes are emitted (decode
    /// walks, container walks). Before C2 these checks lived inside the
    /// armed arms, so an unarmed body (`-> u64` instance function at L2)
    /// compiled `return "x"` silently.
    pub(super) fn apply_fn_exit_guard(&mut self, expr: Box<FitIR>) -> Ret<Box<FitIR>> {
        let Some(ret_l1) = self.structs.ret_l1.clone() else {
            return Ok(expr);
        };
        let src_l1 = self.l1_of(expr.as_ref());
        // ---- compile-time checks first (every level, zero bytes) ----
        match &ret_l1 {
            crate::ir::L1Ty::Struct(schema) => {
                // Cross-nominal reference source: same directed error as the
                // `as` bit.
                if let crate::ir::L1Ty::RefStruct(src) = &src_l1
                    && src.name != schema.name
                {
                    return Err(self.err_here(format!(
                        "cannot freeze 'ref {}' directly as '{}': nominal struct mismatch \
                         (freeze with `q as bytes` first if reinterpreting)",
                        src.name, schema.name
                    )));
                }
            }
            crate::ir::L1Ty::RefStruct(schema) => {
                // Value-form source stays a directed compile error.
                if let crate::ir::L1Ty::Struct(src) = &src_l1 {
                    return Err(self.err_here(format!(
                        "cannot decode value-form struct '{}' directly as `ref {}`: a value-form \
                         struct is `bytes`, not a `list`",
                        src.name, schema.name
                    )));
                }
            }
            crate::ir::L1Ty::Scalar(dst) => {
                // Only scalar returns have a universal nil value. Calls and
                // pinned assignments still obey the normal relation.
                if src_l1.scalar() != Some(ValueTy::Nil)
                    && src_l1.relation_to(&ret_l1) == TypeRelation::Incompatible
                {
                    return Err(self.err_here(format!(
                        "return value expects '{}', got '{}' \
                             (cross-cluster return at every guard level; \
                             use `as {}`)",
                        dst.name(),
                        l1_desc(&src_l1),
                        dst.name()
                    )));
                }
            }
            crate::ir::L1Ty::List(_) | crate::ir::L1Ty::Map(_, _) => {
                // the compile-time check
                // stays at every level (zero bytes).
                self.check_container_assign(&ret_l1, expr.as_ref(), "return value", true)?;
            }
            _ => {}
        }
        // ---- arming decides only the runtime guard bytes ----
        let armed = self
            .structs
            .guard_level
            .exit_guard_arming(self.structs.framed_entry);
        match &ret_l1 {
            L1Ty::Struct(_) => {
                let source = self.value_decode_source(&src_l1);
                // Freezing is required even when boundary validation is disabled.
                if !armed && !matches!(source, DecodeSource::Freeze { .. }) {
                    return Ok(expr);
                }
                let strength = if armed {
                    AsDecodeStrength::Full
                } else {
                    AsDecodeStrength::Retype
                };
                self.plan_guard(expr, ret_l1, GuardSite::Exit, strength, source)
            }
            L1Ty::RefStruct(_) | L1Ty::List(_) | L1Ty::Map(_, _) if armed => self.plan_guard(
                expr,
                ret_l1,
                GuardSite::Exit,
                AsDecodeStrength::Full,
                DecodeSource::Known,
            ),
            _ => Ok(expr),
        }
    }

    fn parse_uint_suffix_cast(token: &Token) -> Option<(ValueTy, Bytecode)> {
        match token {
            Token::Keyword(KwTy::U8) => Some((ValueTy::U8, Bytecode::CU8)),
            Token::Keyword(KwTy::U16) => Some((ValueTy::U16, Bytecode::CU16)),
            Token::Keyword(KwTy::U32) => Some((ValueTy::U32, Bytecode::CU32)),
            Token::Keyword(KwTy::U64) => Some((ValueTy::U64, Bytecode::CU64)),
            Token::Keyword(KwTy::U128) => Some((ValueTy::U128, Bytecode::CU128)),
            _ => None,
        }
    }

    pub(crate) fn build_cast_node(left: Box<FitIR>, ty: ValueTy) -> Box<FitIR> {
        if let Some(inst) = crate::ir::cast_opcode(ty) {
            push_single(inst, left)
        } else {
            debug_assert!(matches!(ty, ValueTy::Bool | ValueTy::Address));
            push_single_p1_hr(true, Bytecode::CTO, ty as u8, left)
        }
    }

    /// MIN R1 same-type short-circuit for COMPILER-AUTO inserted casts
    /// (C12 / absolute design law MIN, necessity criterion ③:
    /// compile-time proven → delete).
    /// `src` is the source's L1 scalar type established by the caller through
    /// the strict derivation chain (`l1_of`: construction / explicit `as` /
    /// decode-guard success retyping, framed-entry parameter typing,
    /// literal-const widths — better safe than sorry, no heuristics). When
    /// `src ≡ ty` the
    /// conversion is a compile-time proven runtime identity and emits ZERO
    /// instructions; every other pair (cross-width, cross-cluster, Unknown,
    /// Dynamic) pays the full `build_cast_node`.
    ///
    /// NEVER route user-written `as` lowering through here: a cast the user
    /// wrote down must survive verbatim (no change / no deletion / no extra
    /// attachments — the
    /// `1 as u8` literal same-width pin above keeps its CU8 so the
    /// serialization and the decompile round-trip stay stable). Only
    /// positions the compiler inserts on its own may call this.
    pub(crate) fn build_cast_node_auto(left: Box<FitIR>, src: ValueTy, ty: ValueTy) -> Box<FitIR> {
        if src == ty {
            return left;
        }
        Self::build_cast_node(left, ty)
    }

    fn build_is_node(subx: Box<FitIR>, ty: ValueTy) -> Box<FitIR> {
        match ty {
            ValueTy::Nil => push_single(Bytecode::TNIL, subx),
            _ => push_single_p1_hr(true, Bytecode::TIS, ty as u8, subx),
        }
    }

    pub(crate) fn extract_literal_value(
        node: &FitIR,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Option<Value>> {
        crate::lang::ir_literal_value(node, policy)
    }

    fn check_uint_literal_overflow(n: u128, ty: ValueTy) -> Rerr {
        match ty {
            ValueTy::U8 if n > u8::MAX as u128 => {
                fail!("integer {} overflows u8 (max: {})", n, u8::MAX)
            }
            ValueTy::U16 if n > u16::MAX as u128 => {
                fail!("integer {} overflows u16 (max: {})", n, u16::MAX)
            }
            ValueTy::U32 if n > u32::MAX as u128 => {
                fail!("integer {} overflows u32 (max: {})", n, u32::MAX)
            }
            ValueTy::U64 if n > u64::MAX as u128 => {
                fail!("integer {} overflows u64 (max: {})", n, u64::MAX)
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn check_literal_as_cast(
        node: &FitIR,
        target_ty: ValueTy,
        policy: &chain_policy::ChainPolicy,
    ) -> Rerr {
        let Some(mut literal) = Self::extract_literal_value(node, policy)? else {
            return Ok(());
        };
        if literal.ty().is_uint() && target_ty.is_uint() {
            let n = literal.extract_u128()?;
            Self::check_uint_literal_overflow(n, target_ty)?;
        }
        match target_ty {
            ValueTy::Bool => literal.cast_bool()?,
            ValueTy::U8 => literal.cast_width(8)?,
            ValueTy::U16 => literal.cast_width(16)?,
            ValueTy::U32 => literal.cast_width(32)?,
            ValueTy::U64 => literal.cast_width(64)?,
            ValueTy::U128 => literal.cast_width(128)?,
            ValueTy::Bytes => literal.cast_bytes()?,
            ValueTy::Address => literal.cast_addr(policy)?,
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn l1_desc(l1: &crate::ir::L1Ty) -> String {
    match l1 {
        crate::ir::L1Ty::Scalar(t) => t.name().to_string(),
        crate::ir::L1Ty::Struct(s) => s.name.clone(),
        crate::ir::L1Ty::RefStruct(s) => format!("ref {}", s.name),
        crate::ir::L1Ty::List(elem) => format!("list<{}>", elem.desc()),
        crate::ir::L1Ty::Map(k, v) => format!("map<{}, {}>", k.desc(), v.desc()),
        crate::ir::L1Ty::Dynamic => "dynamic".to_string(),
        // A table-unmodeled shape — reads like `dynamic` because it
        // carries the Dynamic treatment (framed boundary pass / `as T` hint).
        crate::ir::L1Ty::Opaque => "opaque".to_string(),
        crate::ir::L1Ty::Unknown => "unknown".to_string(),
    }
}

pub(super) fn width_hint(l1: &crate::ir::L1Ty) -> String {
    match l1 {
        crate::ir::L1Ty::Scalar(t) => match t {
            ValueTy::U8 => "u8".to_string(),
            ValueTy::U16 => "u16".to_string(),
            ValueTy::U32 => "u32".to_string(),
            ValueTy::U64 => "u64".to_string(),
            ValueTy::U128 => "u128".to_string(),
            _ => String::new(),
        },
        _ => String::new(),
    }
}

/// Validate the full count before any conversion or machine shift.
fn shift_count_error(width: ValueTy, count: u128) -> Option<String> {
    let bits = width.uint_bits()?;
    (!uint::valid_shift_count(bits.into(), count)).then(|| {
        format!(
            "shift amount {count} must be less than {bits} for '{}'",
            width.name()
        )
    })
}

/// Simulate a runtime scalar operation on two known values. Shifts keep
/// the left width, while other arithmetic promotes both operands.
/// `Some(desc)` = the operation provably faults at runtime (the C8 warning
/// text carries it verbatim). `None` = it succeeds, or the operands are not
/// both uints — a face the G4 cluster check already owns before the fold.
fn const_op_runtime_fault(
    op: OpTy,
    lval: &crate::value::Value,
    rval: &crate::value::Value,
) -> Option<String> {
    use crate::value::Value;
    if matches!(op, OpTy::BSHL | OpTy::BSHR) {
        let (x, y) = (lval.extract_u128().ok()?, rval.extract_u128().ok()?);
        let error = shift_count_error(lval.ty(), y)?;
        return Some(format!("'{x} {} {y}': {error}", op.symbol()));
    }
    let Ok((a, b)) = Value::arithmetic_args2(lval, rval) else {
        return None;
    };
    let width = a.ty();
    let (Ok(x), Ok(y)) = (a.extract_u128(), b.extract_u128()) else {
        return None;
    };
    let sym = op.symbol();
    let pair = format!("'{x} {sym} {y}' over '{}'", width.name());
    if op == OpTy::POW && u32::try_from(y).is_err() {
        return Some(format!("{pair}: the exponent does not fit u32"));
    }
    let faults = uint::width_rule(op.bytecode()).is_some()
        && uint::evaluate(op.bytecode(), width.uint_bits()?.into(), x, y).is_none();
    faults.then(|| match op {
        OpTy::DIV | OpTy::MOD => format!("{pair}: division by zero"),
        _ => format!("{pair}: the result does not fit the width"),
    })
}
