//! Declaration grammar of the vm-side fitshc parser: `function`,
//! `function inline`, `function rv64im`, and `abstract` hook declarations —
//! modifiers and their conflicts, signatures and the
//! parameter/return type grammar (scalars, `list<T>` / `map<K, V>` flat
//! containers, value-form and `ref` struct shapes — D9, §8.2),
//! body acquisition (inline `{ .. }` vs the externally supplied `.fi`
//! body), untyped-parameter preludes, lockscript leaf laws, and the body
//! compile hand-off to [`super::compile_body`].
//!
//! Dependency direction: this module sits between [`super::parse_top`]
//! (the sequential caller) and [`super::compile_body`] (the shared body
//! pipeline); type-position helpers ([`type_token_to_ty`], [`parse_type`])
//! are shared with [`super::collect`]'s lenient pre-scans so the two can
//! never disagree.

use super::compile_body::{BodyOptions, StructEnv};
use super::state::ParseState;
use crate::Token::*;
use crate::contract::Func;
use crate::rt::SourceMap;
use crate::rt::{KwTy, OpTy, Token, TokenSpan};
use crate::value::ValueTy;
use sys::Ret;
use sys::*;

/// Scratch output of [`parse_func_sig`]: the struct names and flat container
/// shapes seen in type positions (plan §8.2/D-S20, §3.6/D9 — the wire stays
/// `Bytes`/`Compo`; the compile-time identity rides this sideband for
/// entry/exit guards, L1 typing, container checks and abstract-hook identity).
/// `last`/`last_container` hold the type most recently consumed by
/// [`parse_type`]; the signature parser drains them into `params` / `ret`.
#[derive(Debug, Clone, Default)]
pub struct SigStructShapes {
    pub last: Option<crate::ir::StructRefShape>,
    pub params: Vec<Option<crate::ir::StructRefShape>>,
    pub ret: Option<crate::ir::StructRefShape>,
    pub last_container: Option<crate::ir::ContainerTypeShape>,
    pub params_container: Vec<Option<crate::ir::ContainerTypeShape>>,
    pub ret_container: Option<crate::ir::ContainerTypeShape>,
    /// the declared scalar return type (`-> u64` etc.) when the
    /// return position held neither a struct shape nor a flat container
    /// shape. The struct/container sidebands carry the nominal identity for
    /// their wire types; scalars had no sideband at all, so
    /// `struct_env_for_sig` left `ret_l1` empty and `return` expressions in
    /// scalar-returning bodies escaped every compile-time check. This field
    /// gives the scalar declaration the same L1 channel.
    pub ret_scalar: Option<ValueTy>,
}

fn is_container_head_kw(tk: &Token, kw: KwTy, spelling: &str) -> bool {
    matches!(tk, Keyword(k) if *k == kw) || matches!(tk, Identifier(s) if s == spelling)
}

/// Parse one flat container element or map key type inside `list<T>` /
/// `map<K, V>`: non-Nil scalar (or valid map key scalar) or a
/// declared value-form struct name. Nested containers, tuples, `ref Struct`,
/// `nil`, and `bool` keys are rejected with directed compile errors.
fn parse_container_elem_shape(
    state: &mut ParseState,
    is_key: bool,
    container_label: &str,
) -> Ret<crate::ir::ContainerElemShape> {
    let role = if is_key {
        "map key"
    } else {
        "container element"
    };
    let Some(tk) = state.current().cloned() else {
        return fail!(
            "{}unexpected end of input: expected {role} type inside `{container_label}`",
            state.pos_here()
        );
    };
    if matches!(tk, Keyword(KwTy::Ref)) {
        let target = state
            .tokens
            .get(state.idx + 1)
            .and_then(|t| t.ident_text())
            .unwrap_or("<Struct>");
        return fail!(
            "{}`ref {target}` cannot be used as a {role} type in `{container_label}`: \
             reference-form structs are forbidden inside containers (store \
             the value form `{target}` instead)",
            state.pos_here()
        );
    }
    if is_container_head_kw(&tk, KwTy::List, "list")
        || is_container_head_kw(&tk, KwTy::Map, "map")
        || is_container_head_kw(&tk, KwTy::Tuple, "tuple")
    {
        return fail!(
            "{}nested container/tuple type {} is not allowed as a {role} in `{container_label}`: \
             container element types are flat (only scalars or value-form structs)",
            state.pos_here(),
            crate::lang::token_desc(&tk)
        );
    }
    if matches!(tk, Keyword(KwTy::Nil)) {
        return fail!(
            "{}`nil` is not a valid {role} type in `{container_label}`",
            state.pos_here()
        );
    }
    if let Some(vt) = type_token_to_ty(&tk) {
        let valid = if is_key {
            crate::ir::ContainerElemTy::is_valid_map_key_scalar(vt)
        } else {
            crate::ir::ContainerElemTy::is_valid_elem_scalar(vt)
        };
        if !valid {
            return fail!(
                "{}`{}` is not a valid {role} type in `{container_label}`{}",
                state.pos_here(),
                vt.name(),
                if is_key {
                    ": map keys must be u8..u128, bytes, address, or a value-form struct"
                } else {
                    ""
                }
            );
        }
        state.advance();
        return Ok(crate::ir::ContainerElemShape::Scalar(vt));
    }
    if let Some(name) = tk.ident_text() {
        let name = name.to_string();
        if state.struct_schema(&name).is_none() {
            return fail!(
                "{}unknown {role} type '{name}' in `{container_label}`: expected a scalar \
                 or a declared value-form struct",
                state.pos_here()
            );
        }
        state.advance();
        return Ok(crate::ir::ContainerElemShape::Struct(name));
    }
    fail!(
        "{}expected {role} type in `{container_label}`, got {}",
        state.pos_here(),
        crate::lang::token_desc(&tk)
    )
}

fn expect_container_close_gt(state: &mut ParseState, container_label: &str) -> Rerr {
    match state.current() {
        Some(Operator(OpTy::GT)) => {
            state.advance();
            Ok(())
        }
        Some(Operator(OpTy::BSHR)) => fail!(
            "{}unexpected '>>' closing `{container_label}`: nested containers are not allowed",
            state.pos_here()
        ),
        Some(Partition(',')) if container_label.starts_with("list") => fail!(
            "{}`list<T>` takes exactly one element type argument (use `map<K, V>` for \
             key-value maps)",
            state.pos_here()
        ),
        other => fail!(
            "{}expected '>' to close `{container_label}`, got {}",
            state.pos_here(),
            crate::lang::token_desc_opt(other)
        ),
    }
}

pub(super) fn parse_type(state: &mut ParseState) -> Ret<Option<ValueTy>> {
    state.sig_structs.last = None;
    state.sig_structs.last_container = None;
    if state.idx >= state.max {
        return Ok(None);
    }
    // `ref <Name>`: the reference-form struct type — a two-token
    // tail with wire base `Compo`. `ref` is exclusive to structs (CN22).
    if let Some(Keyword(KwTy::Ref)) = state.current() {
        let next = state.tokens.get(state.idx + 1);
        if let Some(Keyword(KwTy::List | KwTy::Map | KwTy::Tuple)) = next {
            return fail!(
                "{}`ref` is exclusive to struct types: '{}' is already a container type",
                state.pos_here(),
                crate::lang::token_desc(next.unwrap())
            );
        }
        if let Some(name) = next.and_then(|t| t.ident_text()) {
            let name = name.to_string();
            if state.struct_schema(&name).is_none() {
                return fail!(
                    "{}`ref {}`: '{}' is not a declared struct in scope",
                    state.pos_here(),
                    name,
                    name
                );
            }
            state.advance();
            state.advance();
            state.sig_structs.last = Some(crate::ir::StructRefShape::Ref(name));
            return Ok(Some(ValueTy::Compo));
        }
        return fail!(
            "{}expected a declared struct name after `ref`, got {}",
            state.pos_here(),
            crate::lang::token_desc_opt(next)
        );
    }
    let tk = state.tokens[state.idx].clone();
    let next_is_lt = matches!(state.tokens.get(state.idx + 1), Some(Operator(OpTy::LT)));
    // Flat container annotations: `list<T>`, `map<K, V>`;
    // `tuple<T...>` is not supported; bare `list`/`map`/`tuple` stay dynamic.
    if next_is_lt && is_container_head_kw(&tk, KwTy::Tuple, "tuple") {
        return fail!(
            "{}`tuple<T...>` generic annotation is not supported: tuple \
             remains dynamic — write plain `tuple` instead",
            state.pos_here()
        );
    }
    if next_is_lt && is_container_head_kw(&tk, KwTy::List, "list") {
        state.advance(); // `list`
        state.advance(); // `<`
        let elem = parse_container_elem_shape(state, false, "list<T>")?;
        expect_container_close_gt(state, "list<T>")?;
        state.sig_structs.last_container = Some(crate::ir::ContainerTypeShape::List(elem));
        return Ok(Some(ValueTy::Compo));
    }
    if next_is_lt && is_container_head_kw(&tk, KwTy::Map, "map") {
        state.advance(); // `map`
        state.advance(); // `<`
        let key = parse_container_elem_shape(state, true, "map<K, V>")?;
        if matches!(state.current(), Some(Partition(','))) {
            state.advance();
        } else {
            return fail!(
                "{}expected ',' between key and value types in `map<K, V>`, got {}",
                state.pos_here(),
                crate::lang::token_desc_opt(state.current())
            );
        }
        let val = parse_container_elem_shape(state, false, "map<K, V>")?;
        expect_container_close_gt(state, "map<K, V>")?;
        state.sig_structs.last_container = Some(crate::ir::ContainerTypeShape::Map(key, val));
        return Ok(Some(ValueTy::Compo));
    }
    if let Some(ty) = type_token_to_ty(&tk) {
        state.advance();
        return Ok(Some(ty));
    }
    // A struct NAME in a type position (raw escapes included): the
    // value form rides wire `Bytes`. The name must resolve
    // in the current scope's struct tables (block-level first, then the
    // file-level table); an unknown name stays `None` so the signature
    // parser reports it with the supported-type list.
    if let Some(name) = tk.ident_text()
        && state.struct_schema(name).is_some()
    {
        state.sig_structs.last = Some(crate::ir::StructRefShape::Value(name.to_string()));
        state.advance();
        return Ok(Some(ValueTy::Bytes));
    }
    Ok(None)
}

/// One token → `ValueTy` for the parameter/return type grammar (shared
/// by the full parser above and the lenient unit-function pre-scan so the two
/// can never disagree).
pub(super) fn type_token_to_ty(tk: &Token) -> Option<ValueTy> {
    if let Keyword(k) = tk {
        match k {
            KwTy::U8 => Some(ValueTy::U8),
            KwTy::U16 => Some(ValueTy::U16),
            KwTy::U32 => Some(ValueTy::U32),
            KwTy::U64 => Some(ValueTy::U64),
            KwTy::U128 => Some(ValueTy::U128),
            KwTy::Address => Some(ValueTy::Address),
            KwTy::Bytes => Some(ValueTy::Bytes),
            KwTy::Bool => Some(ValueTy::Bool),
            KwTy::Tuple => Some(ValueTy::Tuple),
            KwTy::List | KwTy::Map => Some(ValueTy::Compo),
            _ => None,
        }
    } else if let Identifier(tn) = tk {
        match tn.as_str() {
            "u8" => Some(ValueTy::U8),
            "u16" => Some(ValueTy::U16),
            "u32" => Some(ValueTy::U32),
            "u64" => Some(ValueTy::U64),
            "u128" => Some(ValueTy::U128),
            "address" => Some(ValueTy::Address),
            "bytes" => Some(ValueTy::Bytes),
            "bool" => Some(ValueTy::Bool),
            "tuple" => Some(ValueTy::Tuple),
            "list" | "map" => Some(ValueTy::Compo),
            _ => None,
        }
    } else {
        None
    }
}

fn reserved_modifier_name(kw: KwTy) -> Option<&'static str> {
    match kw {
        KwTy::Virtual => Some("virtual"),
        KwTy::View => Some("view"),
        KwTy::Pure => Some("pure"),
        KwTy::Struct => Some("struct"),
        // upgraded keywords: reserved at every modifier position
        // (`inner` is special-cased below with the retirement wording).
        KwTy::Ref => Some("ref"),
        KwTy::Define => Some("define"),
        KwTy::Macro => Some("macro"),
        KwTy::Debug => Some("debug"),
        KwTy::Release => Some("release"),
        KwTy::Rv64im => Some("rv64im"),
        KwTy::Account => Some("account"),
        _ => None,
    }
}

fn reject_reserved_modifier(kw: KwTy, context: &str) -> Rerr {
    if kw == KwTy::Inner {
        // §7.2: the `inner` modifier spelling is retired in every form —
        // the directed error points at `inline`, never a generic message.
        return fail!(
            "reserved {} modifier 'inner' is not supported: the 'inner' spelling is \
             retired — write `inline` instead (a NAME `inner` escapes as \
             ``inner``)",
            context
        );
    }
    if let Some(name) = reserved_modifier_name(kw) {
        return fail!("reserved {} modifier '{}' is not supported", context, name);
    }
    Ok(())
}

/// name-position carve-out: a keyword whose NEXT token is `(`, `->` or
/// `{` cannot be continuing a modifier — it sits at the declaration NAME
/// position. The signature parser answers it with the K8 backtick-escape
/// hint instead of the modifier rejection.
fn keyword_at_name_position(tokens: &[Token], idx: usize) -> bool {
    matches!(
        tokens.get(idx + 1),
        Some(Partition('(' | '{')) | Some(Keyword(KwTy::Arrow))
    )
}

pub(super) fn parse_optional_code_modifier(state: &mut ParseState, context: &str) -> Ret<bool> {
    let is_ircode = match state.current() {
        Some(Keyword(KwTy::IrCode)) => {
            state.advance();
            true
        }
        Some(Keyword(KwTy::ByteCode)) => {
            state.advance();
            false
        }
        // `inline` never rejects here: it is dispatched before this pass
        // (`function inline name(..)`), conflicts above, or it IS the name
        // (`function inline(..)`), which the signature parser answers with
        // the K8 escape hint.
        Some(Keyword(KwTy::Inline)) => false,
        Some(Keyword(kw)) => {
            if !keyword_at_name_position(&state.tokens, state.idx) {
                reject_reserved_modifier(*kw, context)?;
            }
            false
        }
        _ => false,
    };
    match state.current() {
        Some(Keyword(KwTy::IrCode)) | Some(Keyword(KwTy::ByteCode)) => {
            fail!("{} code modifier must appear at most once", context)
        }
        Some(Keyword(kw)) => {
            if !keyword_at_name_position(&state.tokens, state.idx) {
                reject_reserved_modifier(*kw, context)?;
            }
            Ok(is_ircode)
        }
        _ => Ok(is_ircode),
    }
}

fn asm_token_text(token: &Token) -> Ret<String> {
    Ok(match token {
        Token::Identifier(s) => s.clone(),
        // §7.3.1: a raw identifier in a `bytecode` body is its name text —
        // `` call edit `self` <sel> `` and `call edit self <sel>` assemble
        // to the same bytes.
        Token::RawIdentifier(s) => s.clone(),
        Token::Integer(n) => n.to_string(),
        Token::Bytes(bytes) => format!("0x{}", hex::encode(bytes)),
        // §7.3: keyword tokens render their SOURCE spelling — the assembler
        // word tables match it (mnemonics `callselfview`.., effects
        // `edit`/`view`/`pure`, call targets `this`/`self`/`upper`/`super`).
        // The old Debug-name snake_case spelled `Self_` as "self_" (the
        // assembler rejected the target word) and compound mnemonics as
        // "call_self_view" (unknown word) — point 2's spelling defect,
        // asm rendering side.
        Token::Keyword(k) => crate::lang::kw_source_spelling(*k),
        Token::Operator(op) => op.symbol().to_string(),
        Token::Partition(c) => c.to_string(),
        other => {
            return fail!(
                "invalid token {} in raw bytecode function",
                crate::lang::token_desc(other)
            );
        }
    })
}

fn raw_bytecode_function(body: &[Token], hosts: vmwire::catalog::HostInterface) -> Ret<Vec<u8>> {
    if body.is_empty() {
        return fail!("raw bytecode function body cannot be empty");
    }

    // Function bodies have already passed through the FitSH tokenizer. Rebuild
    // a token-preserving assembly stream; the assembler then selects raw bytes
    // or readable mnemonics using its existing format detection.
    let mut asm = String::new();
    let mut previous: Option<&Token> = None;
    for token in body {
        let text = asm_token_text(token)?;
        let attach = matches!(
            token,
            Token::Partition(',' | ':' | ')' | ']') | Token::Keyword(KwTy::Dot)
        ) || matches!(
            previous,
            Some(Token::Keyword(KwTy::Dot) | Token::Partition('(' | '['))
        );
        if !asm.is_empty() && !attach {
            asm.push(' ');
        }
        asm.push_str(&text);
        previous = Some(token);
    }

    // The bytecode builder verifies the assembled output before storage.
    crate::rt::assemble_bytecode_for(&asm, hosts)
}

fn parse_rv64im_param_type(
    state: &mut ParseState,
    name: &str,
) -> Ret<(ValueTy, Option<std::rc::Rc<crate::ir::StructSchema>>)> {
    // Capture the declared type token before parse_type() consumes it, so the
    // reject names what the user actually wrote.
    let got = crate::lang::token_desc_opt(state.current());
    let at = state.pos_here();
    match parse_type(state)? {
        Some(ValueTy::Bytes) => {
            // A declared value-form struct name rides
            // wire Bytes — the ABI is UNCHANGED (the call data is the wire);
            // parse_type recorded the shape in sig_structs.last. The schema
            // flows to the kernel body compile as the L1 sideband (the field
            // chains type through it) and, at L3, arms the entry decode
            // guard (ruling IV-1).
            let schema = match state.sig_structs.last.take() {
                Some(crate::ir::StructRefShape::Value(n)) => state.struct_schema(&n),
                _ => None,
            };
            Ok((ValueTy::Bytes, schema))
        }
        _ => fail!(
            "{}rv64im function '{}' parameter type must be bytes or a declared \
             value-form struct (got {}); \
             rv64im kernels take at most one bytes parameter — the call data",
            at,
            name,
            got
        ),
    }
}

pub(super) fn parse_rv64im_function(
    state: &mut ParseState,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Func, String)> {
    let name = state
        .take_ident_name()
        .ok_or_else(|| state.expected_ident_error("rv64im function name"))?;

    let (param_types, arg_name, param_schema) = parse_rv64im_params(state, &name)?;
    match param_types.as_slice() {
        [] | [ValueTy::Bytes] => {}
        _ => {
            return fail!(
                "{}rv64im function '{}' params must be empty or one bytes",
                state.pos_here(),
                name
            );
        }
    }

    if matches!(state.current(), Some(Keyword(KwTy::Arrow))) {
        state.advance();
        let mut wrapped = false;
        if matches!(state.current(), Some(Partition('('))) {
            state.advance();
            wrapped = true;
        }
        let ty = parse_type(state)?;
        if ty != Some(ValueTy::Bytes) {
            return fail!(
                "{}rv64im function '{}' return type must be bytes",
                state.pos_here(),
                name
            );
        }
        if wrapped {
            state.eat_partition(')')?;
        }
    }

    let raw_bytes = take_rv64im_raw_bytes(state, &name, arg_name.as_deref(), param_schema, policy)?;

    let mut func = Func::new(&name)?;
    func = func.types(Some(ValueTy::Bytes), param_types);
    func = if raw_bytes.starts_with(b"\x7fELF") {
        // Minimum memory that still fits the image, the guard, the 2 KiB
        // minimum stack and the declared IO regions: a kernel is not charged
        // for memory it never touches.
        func.rv64im_elf_min_mem_with_cap(
            &raw_bytes,
            1024,
            1024,
            &super::kernel::format_space_cap(),
        )?
    } else {
        func.rv64im_container_bytes_with_cap(raw_bytes, &super::kernel::format_space_cap())?
    };
    Ok((func, name))
}

/// One rv64im kernel parameter list's parse output: the wire types, the
/// first parameter's name (the call-data binding), and the declared
/// value-form struct schema, if any.
type Rv64imParams = (
    Vec<ValueTy>,
    Option<String>,
    Option<std::rc::Rc<crate::ir::StructSchema>>,
);

/// Parameter-list phase of [`parse_rv64im_function`]: `(name: ty, ..)`
/// with the R5 value-form struct schema sideband. Returns the
/// parameter types, the first parameter's name (the kernel's call-data
/// binding) and the declared struct schema, if any.
fn parse_rv64im_params(state: &mut ParseState, name: &str) -> Ret<Rv64imParams> {
    let mut param_types = Vec::new();
    let mut arg_name: Option<String> = None;
    // the parameter's value-form schema (None = a plain `bytes`
    // param or no parameter)
    let mut param_schema: Option<std::rc::Rc<crate::ir::StructSchema>> = None;
    if matches!(state.current(), Some(Partition('('))) {
        state.advance();
        loop {
            while matches!(state.current(), Some(Partition(','))) {
                state.advance();
            }
            if matches!(state.current(), Some(Partition(')'))) {
                state.advance();
                break;
            }
            if state.idx >= state.max {
                return fail!("{}args list not closed (missing ')')", state.pos_here());
            }
            let pname = state
                .take_ident_name()
                .ok_or_else(|| state.expected_ident_error("arg name"))?;
            if arg_name.is_none() {
                arg_name = Some(pname.clone());
            }
            if param_types.len() >= crate::MAX_FUNC_PARAM_LEN {
                return fail!(
                    "rv64im function '{}' takes at most {} parameters",
                    name,
                    crate::MAX_FUNC_PARAM_LEN
                );
            }
            if matches!(
                state.current(),
                Some(Keyword(KwTy::Colon)) | Some(Partition(':'))
            ) {
                state.advance();
            } else {
                return fail!("{}expected ':' after arg name", state.pos_here());
            }
            let (aty, schema) = parse_rv64im_param_type(state, name)?;
            if schema.is_some() {
                // the ABI law caps the parameter list at one — so does the
                // schema sideband
                param_schema = schema;
            }
            param_types.push(aty);
            if matches!(state.current(), Some(Partition(','))) {
                state.advance();
            }
        }
    }
    Ok((param_types, arg_name, param_schema))
}

/// Container-bytes phase of [`parse_rv64im_function`]: `= 0x…` literal,
/// `= CONST` (a D5 non-burnable bake), a native `{ .. }` kernel body
/// lowered here (or pre-lowered bytes injected via `external_rv64im`), or
/// a purely external entry.
fn take_rv64im_raw_bytes(
    state: &mut ParseState,
    name: &str,
    arg_name: Option<&str>,
    param_schema: Option<std::rc::Rc<crate::ir::StructSchema>>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    let raw = if matches!(state.current(), Some(Keyword(KwTy::Assign))) {
        state.advance();
        match state.current().cloned() {
            Some(Bytes(bytes)) => {
                state.advance();
                bytes
            }
            Some(t) if t.ident_text().is_some() => {
                let const_name = t.ident_text().unwrap().to_string();
                state.advance();
                let Some((_, node)) = state.consts.iter().find(|(n, _)| n == &const_name) else {
                    return fail!("{}unknown const '{}'", state.pos_here(), const_name);
                };
                // D5 ruling (2026-12-07): `bytes = CONST` bakes the value
                // into the rv64im kernel container — a burn can never reach
                // it. Record the compile-time face so the slot gate refuses
                // bindings (the recompile bakes the real value). A value-less
                // const on its template placeholder would bake an EMPTY
                // container here, which is not even structurally valid: the
                // template compile cannot represent it, so the directed
                // error asks for a source default (D5=B).
                if state.placeholder_missing_consts
                    && state.placeholder_consts.iter().any(|n| n == &const_name)
                {
                    return fail!(
                        "{}rv64im function kernel data uses the value-less const '{}' — the \
                         template compile would bake an empty container. Give the const a \
                         source default (`const {}: bytes = 0x…`) or use a bytes literal \
                         (kernel-data constants are not burnable)",
                        state.pos_here(),
                        const_name,
                        const_name
                    );
                }
                state.const_compile_time_faces.insert(const_name.clone());
                match crate::lang::ir_literal_value(node.as_ref(), policy)? {
                    Some(crate::value::Value::Bytes(bytes)) => bytes,
                    _ => return fail!("{}const '{}' is not bytes", state.pos_here(), const_name),
                }
            }
            other => {
                return fail!(
                    "rv64im function '{}' requires bytes literal or const, got {}",
                    name,
                    crate::lang::token_desc_opt(other.as_ref())
                );
            }
        }
    } else if matches!(state.current(), Some(Partition('{'))) {
        // Native fitsh kernel body: lower with the fitsh→RV64IM backend.
        // When the build tool already compiled the body (with its `// fitshc:`
        // metadata) it injected the container bytes via `external_rv64im` —
        // consume the tokens and use those bytes; otherwise this is the pure
        // library path and the body lowers here with default metadata.
        let (body_tokens, body_spans) = parse_func_body_tokens_spans(state)?;
        match state.external_rv64im.get(name) {
            Some(bytes) => bytes.clone(),
            None => {
                let (image, references) = super::kernel::compile_kernel_with_references(
                    name,
                    body_tokens,
                    &body_spans,
                    arg_name,
                    &state.libs,
                    &state.consts,
                    &state.macros,
                    &super::kernel::Rv64imBodyMeta::default(),
                    &super::kernel::format_space_cap(),
                    state.file.as_deref(),
                    // the scope's struct table reaches the kernel body
                    // (mainline passed no table — the C3 root cause ①). The
                    // file+block tables are disjoint by the D-S20 no-shadow law.
                    // A value-form struct parameter rides the L1
                    // sideband and arms the entry decode guard at L3 only
                    // (ruling IV-1 — `framed_entry_arming(false)` leaves L2's
                    // external-only arming inert on the kernel-internal edge).
                    &{
                        let mut kenv = state.struct_env_for_kernel();
                        if let Some(schema) = &param_schema {
                            kenv.param_l1 = vec![crate::ir::L1Ty::Struct(schema.clone())];
                            kenv.framed_entry = state.guard_level.framed_entry_arming(false);
                        }
                        kenv
                    },
                    policy,
                )?;
                let references = state.burn_references(references);
                state
                    .const_compile_time_faces
                    .extend(references.erased_refs);
                for (name, count) in references.ref_counts {
                    *state.unclaimed.entry(name).or_default() += count;
                }
                image
            }
        }
    } else {
        state.external_rv64im.get(name).cloned().ok_or_else(|| {
            format!(
                "rv64im function '{}' requires '= 0x...' container bytes or an external_rv64im entry",
                name
            )
        }).map_err(sys::err)?
    };
    Ok(raw)
}

/// `function inline name(params) -> T { body }` — the
/// full-parse validation of an inline declaration. The declaration never
/// becomes a `Func`: an inline function is not independently compiled, takes
/// no function-table slot, has no selector and no runtime identity. Its body
/// was already captured by the block pre-scan
/// ([`super::collect::scan_unit_functions`] into `state.unit_fns`); what this
/// pass adds is the authority check: modifier conflicts, the signature,
/// typed parameters, the mandatory inline body, and the unit-namespace
/// redeclaration check (inline functions share the symbols namespace with
/// consts/macros/functions — §3.2.3).
pub fn parse_inline_function(state: &mut ParseState) -> Ret<()> {
    state.advance(); // `function`
    let helper = match state.current() {
        Some(Keyword(KwTy::Inline)) => "inline",
        Some(Keyword(KwTy::Inner)) => {
            // §7.2: the retired spelling never parses — a directed error
            // pointing at `inline`.
            return fail!(
                "{}'function inner' is retired — write `function inline` instead \
                 ('inner' stays a reserved keyword: a function named inner \
                 is `function `inner`(..)`)",
                state.pos_here()
            );
        }
        _ => {
            return fail!("{}expected 'inline' after 'function'", state.pos_here());
        }
    };
    state.advance();
    // Modifier conflict: helpers never combine with the other
    // function modifiers.
    if matches!(
        state.current(),
        Some(Keyword(KwTy::External | KwTy::IrCode | KwTy::ByteCode))
    ) {
        return fail!(
            "{}function modifier conflict: '{helper}' cannot combine with \
             'external'/'ircode'/'bytecode'",
            state.pos_here()
        );
    }
    let (name, args, _ret_ty) = parse_func_sig(state)?;
    // Parameters bind one spliced argument each — types are required.
    if let Some((pname, _)) = args.iter().find(|(_, t)| t.is_none()) {
        return fail!(
            "{}{helper} function '{}' parameter '{}' must declare its type: {helper} \
             parameters each bind one spliced argument at the call site",
            state.pos_here(),
            name,
            pname
        );
    }
    // An inline/inner declaration only has meaning with an inline `{ .. }` body
    // (no external-body form, no payload forms).
    if !matches!(state.current(), Some(Partition('{'))) {
        return fail!(
            "{}{helper} function '{}' requires an inline '{{ .. }}' body",
            state.pos_here(),
            name
        );
    }
    let (_body_tokens, _body_spans) = parse_func_body_tokens_spans(state)?;
    // Unit-namespace redeclaration check (§3.2.3: one namespace for unit
    // functions ∪ symbols; a repeat is a redeclaration error).
    if state.consts.iter().any(|(n, _)| n == &name) {
        return fail!(
            "{}redeclaration: {helper} function '{}' is already declared as a const",
            state.pos_here(),
            name
        );
    }
    if state.macros.iter().any(|m| m.name == name) {
        return fail!(
            "{}redeclaration: {helper} function '{}' is already declared as a macro",
            state.pos_here(),
            name
        );
    }
    let sign = crate::rt::calc_func_sign(&name);
    if !state.userfunc_signs.insert(sign) {
        return fail!(
            "{}redeclaration: '{}' is already declared as a function or {helper} \
             function of this unit",
            state.pos_here(),
            name
        );
    }
    Ok(())
}

pub fn parse_function(
    state: &mut ParseState,
    consume_kw: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Func, SourceMap, String)> {
    // function external/ircode Name(...) -> Ret { ... }
    // `decl_start` anchors the entry-declaration token range compared
    // against the body file's signature prefix (the `function` keyword).
    let decl_start = if consume_kw {
        state.idx
    } else {
        state.idx.saturating_sub(1) // keyword already consumed by the caller
    };
    if consume_kw {
        state.advance(); // function
    }
    // §7.2: the `function inner` spelling is retired in every form — a
    // directed error pointing at `inline` (never a generic syntax error).
    if matches!(state.current(), Some(Keyword(KwTy::Inner))) {
        return fail!(
            "{}'function inner' is retired — write `function inline` instead ('inner' stays a reserved keyword: a function named inner is \
             `function `inner`(..)`)",
            state.pos_here()
        );
    }
    // `function inline inner …` — the retired spelling never combines with
    // the live modifier; the pair answers the same directed error (it parsed
    // as an inner helper before §7.2).
    if matches!(state.current(), Some(Keyword(KwTy::Inline)))
        && matches!(state.tokens.get(state.idx + 1), Some(Keyword(KwTy::Inner)))
    {
        return fail!(
            "{}'function inner' is retired — write `function inline` instead; \
             'inline' and 'inner' never combine",
            state.pos_here()
        );
    }

    let is_external = if matches!(state.current(), Some(Keyword(KwTy::External))) {
        if state.in_lockscript {
            return fail!(
                "{}'function external' is not allowed in a lockscript",
                state.pos_here()
            );
        }
        state.advance();
        true
    } else {
        false
    };
    let is_raw_bytecode = matches!(state.current(), Some(Keyword(KwTy::ByteCode)));
    let is_ircode = parse_optional_code_modifier(state, "function")?;
    if matches!(state.current(), Some(Keyword(KwTy::External))) {
        return fail!(
            "{}function modifier 'external' must appear before code modifier",
            state.pos_here()
        );
    }
    // modifier-conflict condition of this same pass — 'inline'
    // is only legal directly after 'function' (dispatched before this path),
    // so an 'inline' identifier in the name/modifier position followed by
    // another name or modifier is a conflict. (`function inline(..)` — a
    // function actually named "inline" — falls through untouched.)
    if matches!(state.current(), Some(Keyword(KwTy::Inline)))
        && matches!(
            state.tokens.get(state.idx + 1),
            Some(t)
                if t.ident_text().is_some()
                    || matches!(t, Keyword(KwTy::External | KwTy::IrCode | KwTy::ByteCode))
        )
    {
        return fail!(
            "{}function modifier conflict: 'inline' must appear directly after \
             'function' and cannot combine with 'external'/'ircode'/'bytecode'",
            state.pos_here()
        );
    }

    let (name, args, ret_ty) = parse_func_sig(state)?;
    let (mut body, body_file): ((Vec<_>, Vec<_>), Option<String>) = {
        let (tokens, spans, file) = take_decl_body_tokens(state, decl_start, &name, false, policy)?;
        ((tokens, spans), file)
    };

    if state.in_lockscript {
        check_lockscript_leaf_params(state, &name, &args, &body.0, is_raw_bytecode)?;
    }

    // Setup Func
    let mut func = Func::new(&name)?;
    if is_external {
        func = func.external();
    }

    let (func, compile_args) = bind_function_params(
        state,
        func,
        &name,
        &args,
        ret_ty,
        is_raw_bytecode,
        &mut body,
    )?;

    // Contract-table entries are framed boundaries; whether the boundary is
    // GUARDED is level policy (see `build_sig_struct_env`).
    let struct_env = build_sig_struct_env(state, args.len(), is_external, &name);

    compile_function_body(
        state,
        ParsedFunction {
            func,
            name,
            body_tokens: body.0,
            body_spans: body.1,
            body_file,
            parameters: args,
            compile_args,
            is_ircode,
            is_raw_bytecode,
            struct_env,
        },
        policy,
    )
}

/// body acquisition shared by `parse_function` and the abstract hook
/// (`parse_top::parse_abstract_hook_item`): a declaration without
/// `{ ... }` takes its body from an externally supplied text (the CLI's
/// `.fi` file). An inline body always wins; a signature followed by
/// anything that cannot end a declaration is a missing-`{` typo and falls
/// through to the inline parser for the pre-T2 `expected '{' but got …`
/// diagnostic.
pub(super) fn take_decl_body_tokens(
    state: &mut ParseState,
    decl_start: usize,
    name: &str,
    is_abstract: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Vec<Token>, Vec<TokenSpan>, Option<String>)> {
    if matches!(state.current(), Some(Partition('{'))) {
        let (tokens, spans) = parse_func_body_tokens_spans(state)?;
        Ok((tokens, spans, state.file.clone()))
    } else if super::collect::ends_bodyless_decl(state.current()) {
        let (tokens, spans, file) =
            take_external_body(state, decl_start, name, is_abstract, policy)?;
        Ok((tokens, spans, Some(file)))
    } else {
        let (tokens, spans) = parse_func_body_tokens_spans(state)?;
        Ok((tokens, spans, state.file.clone()))
    }
}

/// The P2SH entry leaf's transfer-tuple arity `(witness, kind, to, p1, p2)`;
/// a declared prefix is padded to this many locals so UNPACK of the
/// 5-tuple fits.
const P2SH_ENTRY_ARITY: usize = 5;

/// The parsed declaration face of one `function` item, ready for the body
/// compile: the partially built `Func` (kind/type bindings applied), the
/// acquired body tokens/spans/file, the parameter-bound compile args, and
/// the signature's struct environment. Consumed by
/// [`compile_function_body`].
struct ParsedFunction {
    func: Func,
    name: String,
    body_tokens: Vec<Token>,
    body_spans: Vec<TokenSpan>,
    body_file: Option<String>,
    parameters: FuncSigArgs,
    compile_args: Vec<(String, ValueTy)>,
    is_ircode: bool,
    is_raw_bytecode: bool,
    struct_env: StructEnv,
}

/// Parameter binding phase of [`parse_function`]: apply the signature's
/// type bindings to `func` and decide the compile-time argument list.
///
/// Parameters that omit their type compile to the `()` signature plus a
/// `param { .. }` prelude injected in front of the body — the exact path a
/// hand-written `param` block takes, so the emitted code is byte-identical.
/// A single untyped parameter binds the whole call data (scalar or tuple);
/// several untyped parameters unpack it (the UNPACK instruction constrains
/// the count). Mixing typed and untyped parameters is rejected: the `()`
/// signature would silently drop the declared type checks.
/// Lockscript leaves take the P2SH transfer tuple
/// `(witness, kind, to, p1, p2)`. A declared prefix is enough: inject
/// `param { .. }` padded to 5 locals so UNPACK of the 5-tuple fits.
/// Zero-param leaves keep the empty prelude (POP argv). Empty ABI.
fn bind_function_params(
    state: &ParseState,
    mut func: Func,
    name: &str,
    args: &[(String, Option<ValueTy>)],
    ret_ty: Option<ValueTy>,
    is_raw_bytecode: bool,
    body: &mut (Vec<Token>, Vec<TokenSpan>),
) -> Ret<(Func, Vec<(String, ValueTy)>)> {
    let (body_tokens, body_spans): (&mut Vec<_>, &mut Vec<_>) = (&mut body.0, &mut body.1);
    let untyped_names: Vec<String> = args
        .iter()
        .filter(|&(_n, t)| t.is_none())
        .map(|(n, _t)| n.clone())
        .collect();
    let compile_args: Vec<(String, ValueTy)> = if state.in_lockscript && !is_raw_bytecode {
        let mut names: Vec<String> = args.iter().map(|(n, _)| n.clone()).collect();
        func = func.types(None, Vec::new());
        if names.is_empty() {
            Vec::new()
        } else {
            while names.len() < P2SH_ENTRY_ARITY {
                names.push(format!("__p{}", names.len()));
            }
            inject_param_prelude(body_tokens, body_spans, &names);
            Vec::new()
        }
    } else if untyped_names.is_empty() {
        let arg_types: Vec<ValueTy> = args.iter().map(|(_, t)| t.unwrap()).collect();
        func = func.types(ret_ty, arg_types);
        args.iter().map(|(n, t)| (n.clone(), t.unwrap())).collect()
    } else {
        if untyped_names.len() != args.len() {
            return fail!(
                "{}function '{}' mixes typed and untyped parameters: either annotate \
                 every parameter or omit every type",
                state.pos_here(),
                name
            );
        }
        if is_raw_bytecode {
            // A `bytecode` body is a raw assembly stream — a `param` prelude
            // has no meaning there (same as a hand-written one).
            return fail!(
                "{}function '{}' omits parameter types, which requires the FitSH \
                 'param {{ .. }}' prelude; a 'bytecode' body is a raw assembly \
                 stream and cannot carry one",
                state.pos_here(),
                name
            );
        }
        func = func.types(ret_ty, Vec::new());
        inject_param_prelude(body_tokens, body_spans, &untyped_names);
        Vec::new()
    };
    Ok((func, compile_args))
}

/// Signature struct-environment phase of [`parse_function`]: the L1
/// sidebands of the declared types, the boundary guard arming, and the
/// D13-a loud warning.
///
/// A function-level `bytecode` modifier makes the body a complete assembly
/// stream, so no FitSH parameter prelude or local-slot allocation is added.
/// Contract-table entries are framed boundaries; whether the boundary is
/// GUARDED is level policy (C4, plan §2.4 — registration table
/// C①): L2 arms `function external` only (state isolation —
/// instance-internal callers are not an unenumerable edge, ruling II-2),
/// L3 arms the whole framed table (insurance tier, C⑦), L0/L1 arm
/// nothing. `external` rides along so the exit-guard dispatcher can see
/// the contract boundary.
fn build_sig_struct_env(
    state: &mut ParseState,
    args_len: usize,
    is_external: bool,
    fname: &str,
) -> StructEnv {
    let mut struct_env = state.struct_env_for_sig(args_len);
    struct_env.external = is_external;
    struct_env.framed_entry = state.guard_level.framed_entry_arming(is_external);
    // D13-a loud warning (extended to L0/L1, three-round ladder): an
    // `external` function whose signature carries struct/container shapes
    // compiles with NO boundary decode guards at these levels — say so,
    // loudly, at zero byte cost (tool-side only).
    if is_external
        && matches!(
            state.guard_level,
            crate::lang::syntax::GuardLevel::L0 | crate::lang::syntax::GuardLevel::L1
        )
        && (struct_env.param_l1.iter().any(|l1| {
            matches!(
                l1,
                crate::ir::L1Ty::Struct(_)
                    | crate::ir::L1Ty::RefStruct(_)
                    | crate::ir::L1Ty::List(_)
                    | crate::ir::L1Ty::Map(_, _)
            )
        }) || matches!(
            struct_env.ret_l1.as_ref(),
            Some(crate::ir::L1Ty::Struct(_))
                | Some(crate::ir::L1Ty::RefStruct(_))
                | Some(crate::ir::L1Ty::List(_))
                | Some(crate::ir::L1Ty::Map(_, _))
        ))
    {
        // Guard-rail 4 faces the same set: a contract that exposes struct
        // parameters across the external boundary should be at least L2
        // (cross-level interop is non-compositional — the system is only as
        // strong as the lowest level, plan §2.4). One loud line covers both
        // obligations; warnings never fail the build.
        state.warnings.push(format!(
            "guard level {}: 'function external {}' exposes struct/container types in its signature but external boundary decode guards are OFF at this level (cross-level interop expects >= L2 for contracts exposing struct parameters)",
            state.guard_level.name(),
            fname
        ));
    }
    struct_env
}

/// Body-compile phase of [`parse_function`]: raw-assembly bodies assemble
/// directly; everything else goes through the shared
/// `BodyOptions::compile` (warnings, relocation record, the
/// DEF-h11-2 CodeTooLong naming) and lands on `func`.
fn compile_function_body(
    state: &mut ParseState,
    parsed: ParsedFunction,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Func, SourceMap, String)> {
    let ParsedFunction {
        mut func,
        name,
        body_tokens,
        body_spans,
        body_file,
        parameters,
        compile_args,
        is_ircode,
        is_raw_bytecode,
        struct_env,
    } = parsed;
    let body_file = body_file.as_deref(); // errors inside the body carry its positions
    let source_map = if is_raw_bytecode {
        let codes = raw_bytecode_function(&body_tokens, state.hosts)?;
        func = func.bytecode(codes)?;
        SourceMap::default()
    } else {
        let libs_for_leaf: Vec<(String, field::Address)> = if state.in_lockscript {
            let all_names: Vec<String> = state.libs.iter().map(|(n, _)| n.clone()).collect();
            let used = leaf_referenced_lib_names(&body_tokens, &state.unit_fns, &all_names);
            state
                .libs
                .iter()
                .filter(|(n, _)| used.iter().any(|u| u == n))
                .cloned()
                .collect()
        } else {
            state.libs.clone()
        };
        if state.in_lockscript {
            state.lockscript_last_libs = libs_for_leaf.iter().map(|(_, a)| *a).collect();
        }
        let libs_some: Vec<super::compile_body::LibSlotEntry> =
            super::compile_body::libs_to_slot_entries(&libs_for_leaf);
        let body = BodyOptions {
            hosts: state.hosts,
            args: compile_args,
            libs: &libs_some,
            consts: &state.consts,
            macros: &state.macros,
            spans: &body_spans,
            file: body_file,
            call_table: Some(&state.call_table),
            unit_fns: state.unit_fns.clone(),
            assert_mode: state.assert_lines.into(),
            require_as_assert: state.require_as_assert,
            structs: Some(&struct_env),
            ..Default::default()
        }
        .compile(body_tokens, is_ircode, policy)
        .map_err(|mut e| {
            if e.code == crate::rt::ItrErrCode::CodeTooLong.sys_code() {
                e.msg = format!("function '{name}': {}", e.msg);
            }
            e
        })?;
        if is_ircode
            && !state.in_lockscript
            && let Some(indent) = &state.only_fn_body_indent
        {
            state.only_fn_source_body = Some(format_source_body(
                state,
                &parameters,
                &body.parsed,
                indent,
                policy,
            )?);
        }
        state.warnings.extend(body.parsed.warnings);
        // IR records carry counts but no byte ranges. Lockscript leaves
        // belong to their own unit and use the source-order leaf index.
        let rec = state.burn_references(body.parsed.references);
        if state.in_lockscript {
            state.lockscript_burn_records.push((
                state.lockscript_name.clone(),
                state.lockscript_leaves.len(),
                rec,
            ));
        } else {
            let sign = crate::rt::calc_func_sign(&name);
            state.burn_records.push((
                state.contract_name.clone(),
                super::burn::FuncCodeTarget::UserFunc(sign),
                rec,
            ));
        }
        func = func.compiled(body.code)?;
        body.parsed.source_map
    };

    Ok((func, source_map, name))
}

/// Prepend `param { a b .. }` tokens (and matching spans) to a body. The
/// synthesized tokens carry no position (line 0), exactly like the
/// auto-appended terminal `end`; emitted code and source-map param names are
/// identical to a hand-written prelude.
fn inject_param_prelude(
    body_tokens: &mut Vec<Token>,
    body_spans: &mut Vec<TokenSpan>,
    names: &[String],
) {
    let mut prelude = vec![Token::Keyword(KwTy::Param), Token::Partition('{')];
    for (i, name) in names.iter().enumerate() {
        if i > 0 {
            prelude.push(Token::Partition(','));
        }
        prelude.push(Token::Identifier(name.clone()));
    }
    prelude.push(Token::Partition('}'));
    let prelude_spans = vec![TokenSpan::NONE; prelude.len()];
    body_spans.splice(0..0, prelude_spans);
    body_tokens.splice(0..0, prelude);
}

/// Libraries a lockscript leaf actually references (`LibName::` and, via
/// spliced helpers, the same scan of those helpers). Order follows `all`.
fn leaf_referenced_lib_names(
    body: &[Token],
    unit_fns: &[crate::lang::SpliceFn],
    all: &[String],
) -> Vec<String> {
    let mut used = std::collections::BTreeSet::new();
    let mut visited = std::collections::BTreeSet::new();
    scan_leaf_lib_refs(body, unit_fns, all, &mut used, &mut visited);
    all.iter().filter(|n| used.contains(*n)).cloned().collect()
}

fn scan_leaf_lib_refs(
    tokens: &[Token],
    unit_fns: &[crate::lang::SpliceFn],
    all: &[String],
    used: &mut std::collections::BTreeSet<String>,
    visited: &mut std::collections::BTreeSet<String>,
) {
    for i in 0..tokens.len() {
        // `codecall <lib>.<selector>(..)` claims its target lib too — the
        // splice target resolves through the same injected binding as the
        // `Lib::` Use form, so the scanner must see both shapes.
        if matches!(tokens[i], Keyword(KwTy::CodeCall)) {
            if let Some(n) = tokens.get(i + 1).and_then(|t| t.ident_text())
                && all.iter().any(|a| a == n)
                && matches!(tokens.get(i + 2), Some(Keyword(KwTy::Dot)))
            {
                used.insert(n.to_string());
            }
            continue;
        }
        let Some(n) = tokens[i].ident_text() else {
            continue;
        };
        if all.iter().any(|a| a == n) && matches!(tokens.get(i + 1), Some(Keyword(KwTy::DColon))) {
            used.insert(n.to_string());
        }
        if matches!(tokens.get(i + 1), Some(Partition('(')))
            && let Some(uf) = unit_fns.iter().find(|f| f.name == n)
            && visited.insert(n.to_string())
        {
            scan_leaf_lib_refs(&uf.tokens, unit_fns, all, used, visited);
        }
    }
}

/// A function signature's parameters: each entry is `(name, Some(ty))` when
/// declared `name: ty`, or `(name, None)` when the type is omitted.
/// A lockscript leaf's 4th and 5th parameters are the asset payload. Their
/// type depends on the transfer action (`kind`), so a declared type would
/// not be checked and must not be written. Declaring either slot requires
/// a comparison on the kind parameter in the leaf body.
fn check_lockscript_leaf_params(
    state: &ParseState,
    name: &str,
    args: &[(String, Option<ValueTy>)],
    body: &[Token],
    raw_bytecode: bool,
) -> Ret<()> {
    if args.len() > P2SH_ENTRY_ARITY {
        return fail!(
            "{}lockscript leaf '{}': at most {} parameters (witness, kind, to, and two asset slots)",
            state.pos_here(),
            name,
            P2SH_ENTRY_ARITY
        );
    }
    let asset: Vec<&str> = args.iter().skip(3).map(|(n, _)| n.as_str()).collect();
    if asset.is_empty() {
        return Ok(());
    }
    for (n, ty) in args.iter().skip(3) {
        if ty.is_some() {
            return fail!(
                "{}lockscript leaf '{}': parameter '{}' is an asset payload and must not \
                 declare a type; compare the kind parameter to tell the assets apart",
                state.pos_here(),
                name,
                n
            );
        }
    }
    let kind_name = &args[1].0;
    if raw_bytecode || !leaf_compares_param(body, kind_name) {
        return fail!(
            "{}lockscript leaf '{}': asset parameter {} requires a comparison on '{}' \
             (the transfer action kind), for example `require N, {} == 12`",
            state.pos_here(),
            name,
            asset.join(", "),
            kind_name,
            kind_name
        );
    }
    Ok(())
}

fn leaf_compares_param(body: &[Token], kind_name: &str) -> bool {
    fn is_cmp(tok: &Token) -> bool {
        matches!(
            tok,
            Operator(
                crate::rt::OpTy::EQ
                    | crate::rt::OpTy::NEQ
                    | crate::rt::OpTy::GT
                    | crate::rt::OpTy::LT
                    | crate::rt::OpTy::GE
                    | crate::rt::OpTy::LE
            )
        )
    }
    for (i, tok) in body.iter().enumerate() {
        if tok.ident_text() != Some(kind_name) {
            continue;
        }
        let prev = i > 0 && is_cmp(&body[i - 1]);
        let next = i + 1 < body.len() && is_cmp(&body[i + 1]);
        if prev || next {
            return true;
        }
    }
    false
}

pub type FuncSigArgs = Vec<(String, Option<ValueTy>)>;

/// `{file}:{line}:{col}: ` position prefix for a token of an externally
/// supplied body text. Falls back to the plain file name when the span
/// table cannot identify the token.
fn external_pos(file: &str, spans: &[TokenSpan], idx: usize) -> String {
    match spans.get(idx) {
        Some(span) if span.known() => format!("{file}:{span}: "),
        _ => format!("{file}: "),
    }
}

/// `line:col` of a body-file token, `?` when unknown.
fn external_span(spans: &[TokenSpan], idx: usize) -> String {
    spans
        .get(idx)
        .filter(|s| s.known())
        .map(|s| s.to_string())
        .unwrap_or_else(|| "?".to_string())
}

/// fetch the body of a bodyless declaration from `state.external_bodies`,
/// checking the signature token by token. `decl_start..state.idx` spans the
/// entry declaration (`function`/`abstract` keyword through the signature);
/// the body source must repeat that exact token prefix before its `{`.
/// Returns the body tokens (inside the braces), their spans (line/columns of
/// the body file, so body errors use the `.fi` file's own positions) and the
/// display file name to compile against. The vm reads no file: the text was
/// supplied by the build tool.
pub(super) fn take_external_body(
    state: &mut ParseState,
    decl_start: usize,
    name: &str,
    is_abstract: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Vec<Token>, Vec<TokenSpan>, String)> {
    let kind = if is_abstract { "abstract" } else { "function" };
    // Owned clone: the flavor-marker flag below mutates `state`, so the body
    // must not keep a borrow alive.
    let body = state.external_bodies.get(name).cloned().ok_or_else(|| {
        sys::Error::fault(format!(
            "{}{kind} '{name}' is declared without a body; write the body inline with \
             '{{ ... }}' or supply it as an external body (the CLI uses a sibling \
             {name}.fi file or --body {name}=<path>)",
            state.pos_prefix(state.idx)
        ))
    })?;

    let (tokens, spans) = crate::lang::Tokenizer::new(body.text.as_bytes(), policy.clone())
        .parse_with_spans()
        .map_err(|e| sys::Error::fault(format!("{}: {kind} '{name}': {e}", body.file)))?;
    // the body file may carry `function debug/release <name>(..)` markers
    // (and statement markers inside the body); the entry declaration arriving
    // here is already stripped of its marker, so the body text is stripped
    // with the same flavor first — the marker token disappears from the
    // signature and the other half of a pair (if any) is dropped whole.
    // Markers seen here must reach the flavor compile driver: when only the
    // bodies carry them, the entry token stream reports `markers_present ==
    // false` and the two-pass compile would wrongly reuse pass 1 (debug
    // statements left in the release artifact).
    let (tokens, spans) = {
        let (t, s, info) =
            super::debug_flavor::strip_for_flavor(tokens, spans, state.flavor, Some(&body.file))
                .map_err(|e| sys::Error::fault(format!("{}: {kind} '{name}': {e}", body.file)))?;
        if info.markers_present {
            state.external_body_markers = true;
        }
        (t, s)
    };

    // The body of a signature-bearing token stream starts at its first `{`:
    // signatures (modifiers, name, parameter list, return type) contain no
    // brace tokens.
    let brace = tokens
        .iter()
        .position(|t| matches!(t, Partition('{')))
        .ok_or_else(|| {
            sys::Error::fault(format!(
                "{}{kind} '{name}': body file {} contains no '{{' — expected \
                 '{kind} ... {{ ... }}'",
                state.pos_prefix(state.idx),
                body.file
            ))
        })?;

    // Signature comparison, token by token (modifiers, parameters, return
    // type): a mismatch reports the position on both sides.
    let entry_sig = &state.tokens[decl_start..state.idx];
    let file_sig = &tokens[..brace];
    if entry_sig != file_sig {
        return Err(sys::Error::fault(signature_mismatch_msg(
            state, decl_start, &body.file, file_sig, &spans, kind, name,
        )));
    }

    // Capture the balanced-brace body; a body file holds exactly one
    // definition and nothing after it.
    let mut depth = 1usize;
    let mut j = brace + 1;
    while j < tokens.len() && depth > 0 {
        match &tokens[j] {
            Partition('{') => depth += 1,
            Partition('}') => depth -= 1,
            _ => {}
        }
        j += 1;
    }
    if depth != 0 {
        return Err(sys::Error::fault(format!(
            "{}{kind} '{name}': body file {} does not close the function body \
             (missing '}}')",
            state.pos_prefix(state.idx),
            body.file
        )));
    }
    let body_end = j - 1; // index of the closing '}'
    if j < tokens.len() {
        return Err(sys::Error::fault(format!(
            "{}unexpected token {} after the function body in {} — a body file \
             holds exactly one function definition",
            external_pos(&body.file, &spans, j),
            crate::lang::token_desc(&tokens[j]),
            body.file
        )));
    }

    let body_tokens = tokens[brace + 1..body_end].to_vec();
    let body_spans = spans[brace + 1..body_end].to_vec();
    Ok((body_tokens, body_spans, body.file.clone()))
}

/// Build the two-sided signature mismatch error: the entry declaration's
/// position and the body file's position both carry `file:line:col`.
fn signature_mismatch_msg(
    state: &ParseState,
    decl_start: usize,
    body_file: &str,
    file_sig: &[Token],
    file_spans: &[TokenSpan],
    kind: &str,
    name: &str,
) -> String {
    let entry_sig = &state.tokens[decl_start..state.idx];
    for (i, (a, b)) in entry_sig.iter().zip(file_sig.iter()).enumerate() {
        if a != b {
            return format!(
                "{}{kind} '{name}' signature differs from body file {}:{}: entry \
                 declares {}, body file declares {}",
                state.pos_prefix(decl_start + i),
                body_file,
                external_span(file_spans, i),
                crate::lang::token_desc(a),
                crate::lang::token_desc(b)
            );
        }
    }
    // One signature is a strict prefix of the other: point each side at its
    // first extra token (the shorter side reports its end position).
    let common = entry_sig.len().min(file_sig.len());
    format!(
        "{}{kind} '{name}' signature differs from body file {}:{}: entry declares \
         {} signature tokens, body file has {}",
        state.pos_prefix((decl_start + common).min(state.max)),
        body_file,
        external_span(file_spans, common),
        entry_sig.len(),
        file_sig.len()
    )
}

pub fn parse_func_sig(state: &mut ParseState) -> Ret<(String, FuncSigArgs, Option<ValueTy>)> {
    // Name(args?) -> Ret
    let name = state
        .take_ident_name()
        .ok_or_else(|| state.expected_ident_error("function name"))?;

    state.sig_structs = Default::default();
    let mut args: FuncSigArgs = Vec::new();
    if let Some(Partition('(')) = state.current() {
        state.advance();
        loop {
            while let Some(Partition(',')) = state.current() {
                state.advance();
            }
            if let Some(Partition(')')) = state.current() {
                state.advance();
                break;
            }
            if state.idx >= state.max {
                return fail!("{}args list not closed (missing ')')", state.pos_here());
            }

            // arg: type
            let arg_name = state
                .take_ident_name()
                .ok_or_else(|| state.expected_ident_error("parameter name"))?;

            // ':' — optional since T4: `function entry(x)` declares x
            // without a type and the whole call data binds to it.
            if let Some(Keyword(KwTy::Colon)) = state.current() {
                state.advance();
            } else if let Some(Partition(':')) = state.current() {
                state.advance();
            } else if matches!(state.current(), Some(Partition(',' | ')'))) {
                args.push((arg_name, None));
                if let Some(Partition(',')) = state.current() {
                    state.advance();
                }
                continue;
            } else {
                return fail!(
                    "{}expected ':' or ',' after parameter '{}' (a parameter either \
                     declares 'name: type' or omits the type entirely)",
                    state.pos_here(),
                    arg_name
                );
            }

            // type
            let rtype = parse_type(state)?;
            let arg_struct = state.sig_structs.last.take();
            let arg_container = state.sig_structs.last_container.take();
            let aty = match rtype {
                Some(t) => t,
                None => {
                    return fail!(
                        "{}unknown type for parameter '{}': got {} (supported: u8, \
                         u16, u32, u64, u128, address, bytes, bool, tuple, list, map, \
                         list<T>, map<K, V>, a declared struct name, `ref <StructName>`)",
                        state.pos_here(),
                        arg_name,
                        crate::lang::token_desc_opt(state.current())
                    );
                }
            };
            aty.check_func_argv_type()?;
            state.sig_structs.params.push(arg_struct);
            state.sig_structs.params_container.push(arg_container);
            args.push((arg_name, Some(aty)));

            // comma
            if let Some(Partition(',')) = state.current() {
                state.advance();
            }
        }
    }

    // -> Ret
    let mut ret_ty = None;
    if let Some(Keyword(KwTy::Arrow)) = state.current() {
        state.advance();

        // Optional parenthesized return type, but if '(' appears then ')' is required.
        let mut wrapped = false;
        if let Some(Partition('(')) = state.current() {
            state.advance();
            wrapped = true;
        }

        if state.idx >= state.max {
            return fail!("expected return type");
        }
        let rtype = parse_type(state)?;
        let ret_struct = state.sig_structs.last.take();
        let ret_container = state.sig_structs.last_container.take();

        ret_ty = match rtype {
            Some(t) => Some(t),
            None => {
                return fail!(
                    "unknown return type: got {} (supported: u8, u16, u32, u64, \
                     u128, address, bytes, bool, tuple, list, map, list<T>, map<K, V>, \
                     a declared struct name, `ref <StructName>`)",
                    crate::lang::token_desc_opt(state.current())
                );
            }
        };
        state.sig_structs.ret = ret_struct;
        state.sig_structs.ret_container = ret_container;
        // A return type that carried no struct/container shape IS the
        // scalar declaration (wire `ValueTy` is the whole type there).
        state.sig_structs.ret_scalar =
            if state.sig_structs.ret.is_none() && state.sig_structs.ret_container.is_none() {
                ret_ty
            } else {
                None
            };

        if wrapped {
            if let Some(Partition(')')) = state.current() {
                state.advance();
            } else {
                return fail!("{}expected ')' after return type", state.pos_here());
            }
        }
    }

    Ok((name, args, ret_ty))
}

pub fn parse_func_body_tokens(state: &mut ParseState) -> Ret<Vec<Token>> {
    parse_func_body_tokens_spans(state).map(|(tokens, _)| tokens)
}

/// body tokens with their span sidecar (a contiguous slice of the
/// outer stream), so body-level errors carry positions.
pub fn parse_func_body_tokens_spans(state: &mut ParseState) -> Ret<(Vec<Token>, Vec<TokenSpan>)> {
    state.eat_partition('{')?;
    let start = state.idx;
    let mut inner = Vec::new();
    let mut depth = 1;
    while state.idx < state.max {
        let t = &state.tokens[state.idx];
        if let Partition('{') = t {
            depth += 1;
        }
        if let Partition('}') = t {
            depth -= 1;
        }
        if depth == 0 {
            state.advance(); // consume closing }
            let spans = state
                .spans
                .get(start..state.idx - 1)
                .unwrap_or(&Vec::new())
                .to_vec();
            return Ok((inner, spans));
        }
        inner.push(t.clone());
        state.advance();
    }
    Err(state.err_here("bracket mismatch: function body not closed (missing '}')".to_string()))
}

/// The declaration and the checked FitIR coexist here, including when the
/// body was supplied in a separate .fi file. Only the text leaves this pass.
fn format_source_body(
    state: &ParseState,
    parameters: &FuncSigArgs,
    body: &crate::lang::syntax::ParserEmit,
    indent: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    use crate::lang::{BodyDeclarations, format_ir_body_in};
    use crate::rt::FnParamShape;

    // Typed and untyped signatures both supply a prelude. An explicit
    // `param { ... }` in a zero-argument function belongs to the body.
    let map = &body.source_map;
    let names: Vec<_> = parameters.iter().map(|(name, _)| name.as_str()).collect();
    let manual = names.is_empty() && map.param_names().is_some();
    let external_names: Vec<_> = state
        .consts
        .iter()
        .map(|(name, _)| name.as_str())
        .chain(state.libs.iter().map(|(name, _)| name.as_str()))
        .chain(state.unit_fns.iter().map(|func| func.name.as_str()))
        .collect();
    let call_arity = |call| {
        let entry = state
            .call_table
            .resolve_call(call, |idx| Some(map.lib(idx)?.name.as_str()))?;
        Some(match entry.shape {
            FnParamShape::Zero => 0,
            FnParamShape::Typed(n) | FnParamShape::Untyped(n) => n,
        })
    };
    format_ir_body_in(
        &body.irnode,
        Some(map),
        indent,
        policy,
        state.hosts,
        BodyDeclarations {
            parameters: (!manual).then_some(names.as_slice()),
            external_names: &external_names,
            call_arity: Some(&call_arity),
        },
    )
}
