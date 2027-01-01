//! Top-level source walk of the vm-side fitshc parser: the optional
//! `pragma fitsh <version>` directive, file-level `struct` declarations
//! (D-S20 shared table), every `contract` / `lockscript` block (per-block
//! struct tables, `define` macro collection, the block's domain-table items
//! — consts, library/inherit rows, functions, inline helpers, rv64im
//! kernels, abstract hooks — with their redeclaration/cap laws), and the
//! post-block `debug <name> { .. }` / `include "path"` trailer.
//!
//! Dependency direction: declaration grammar lives in [`super::parse_func`]
//! (signatures, bodies, external `.fi` acquisition), pre-scan tables in
//! [`super::collect`], the compile step in [`super::compile_body`], and all
//! mutable parse state in [`super::state`]. This module owns the sequential
//! cursor over `ParseState` and the cross-file naming gates
//! (unit-namespace redeclaration, value/address slot separation).
//!
//! Grammar covered: the file level of the fitsh language (everything
//! outside a function body — see the plan's §domain-table and §8.11
//! D-S20 struct-scope law).

use super::USER_SLOT_MAX;
use super::compile_body::BodyOptions;
use super::parse_func::{
    parse_func_sig, parse_function, parse_inline_function, parse_optional_code_modifier,
    parse_rv64im_function,
};
use super::state::{FITSH_CURRENT_VERSION, FitshVersion, MacroDef, ParseState};
use hvm_address::VmPolicyExt as _;
use std::collections::HashSet;

use crate::contract::{Abst, Contract};
use crate::rt::Token::*;
use crate::rt::{AbstCall, KwTy, calc_func_sign};
use crate::value::ValueTy;
use sys::Ret;
use sys::*;

/// index of the `}` closing the contract-block body that opens at
/// `open` (which points just past the block's opening `{`). Best-effort
/// balanced walk over the pre-scanned token slice; on imbalance it returns
/// the end of input and the sequential parse reports the real error.
fn block_close_index(tokens: &[crate::rt::Token], open: usize) -> usize {
    let mut depth = 1usize;
    let mut i = open;
    while i < tokens.len() {
        match &tokens[i] {
            crate::rt::Token::Partition('{') => depth += 1,
            crate::rt::Token::Partition('}') => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
        i += 1;
    }
    tokens.len()
}

pub fn parse_top_level(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    parse_optional_pragma(state)?;
    state.skip_soft_separators();

    // file-level `struct` declarations build their
    // shared table up front, so a block that appears BEFORE the textual
    // declaration still resolves the name (forward references). Block-level
    // tables are built at each block opening below.
    {
        let scan = super::collect::scan_unit_structs(&state.tokens)?;
        build_scope_structs(state, &scan.file_decls)?;
    }

    // one cross-contract call-check table per `contract` block,
    // built up front from token slices (forward references inside a block
    // keep working). Each block's check surface is its own functions (rv64im
    // included) plus its own direct parents and libraries with loaded
    // headers — in a multi-contract file a sibling block's functions,
    // parents or libraries never leak into another block's checks.
    // Same-name functions in several direct parents warn per block, in file
    // order. `inherit` / `library` items may appear anywhere in the block,
    // so the reference names come from a token pre-scan, not the sequential
    // parse. `header_checks_enabled` (false = `--no-header-check`) gates the
    // header-derived NAME checks (parent/library "not found" fabrications
    // must not happen without loaded headers); the ARGUMENT checks follow
    // the signature table itself (C2/G3 — own signatures are scanned from
    // the source regardless of the switch).
    let block_tables = super::collect::build_contract_call_tables(
        &state.tokens,
        &state.header_tables,
        &mut state.warnings,
        state.header_checks_enabled,
    );
    let mut parsed_blocks = 0usize;

    // every contract / lockscript block in file order; each contract
    // block reassigns the legacy single-contract `contract`/`contract_name`
    // output, so after a multi-block file those fields keep the **last**
    // contract (last-wins, decision C-9). Lockscripts do not touch that.
    let mut saw_block = false;
    loop {
        state.skip_soft_separators();
        let is_lockscript = matches!(state.current(), Some(Keyword(KwTy::Lockscript)));
        let is_contract = matches!(state.current(), Some(Keyword(KwTy::Contract)));
        let is_struct = matches!(state.current(), Some(Keyword(KwTy::Struct)));
        if !is_lockscript && !is_contract && !is_struct {
            break;
        }
        // A file-level `struct` declaration. Its schema
        // was already built up front (see `build_file_structs` above — the
        // file-level table is shared across every block of the file, so
        // declarations after a block resolve too); this arm re-parses the
        // declaration to consume its tokens at the sequential position.
        if is_struct {
            let (_name, _fields) = parse_struct_decl(state)?;
            continue;
        }
        state.advance();
        let kind = if is_lockscript {
            "lockscript"
        } else {
            "contract"
        };
        let name = state
            .take_ident_name()
            .ok_or_else(|| state.expected_ident_error(&format!("{kind} name")))?;
        if state.all_contracts.iter().any(|(n, _)| *n == name)
            || state.all_lockscripts.iter().any(|s| s.name == name)
        {
            return fail!("{}duplicate {kind} '{name}'", state.pos_here());
        }
        if saw_block {
            // Reset per-block state; consts/macros stay file-level. The
            // block-level struct table resets per D-S20 (each contract /
            // lockscript block owns its own table; the file-level table is
            // never reset). The finished block's `library` / `inherit`
            // tables were already flushed into the per-unit sidecars at its
            // completion (unit bucketing) — `libs`/`inherit_slots` are
            // empty here and the per-block reset below stays for clarity.
            reset_per_block_state(state);
        }
        open_contract_block(
            state,
            &name,
            is_lockscript,
            block_tables.get(parsed_blocks).cloned().unwrap_or_default(),
        )?;
        parsed_blocks += 1;

        loop {
            state.skip_soft_separators();
            if let Some(Partition('}')) = state.current() {
                state.advance();
                break;
            }
            parse_contract_body_item(state, policy)?;
        }
        finish_principal_block(state, is_lockscript, policy)?;
        state.in_lockscript = false;
        saw_block = true;
    }
    if !saw_block && !state.allow_tests_only {
        return fail!(
            "{}expected a contract or lockscript declaration",
            state.pos_here()
        );
    }

    // top-level test material after the contract — `debug <name> { .. }`
    // sections and `include "path"` lines. Sections are skipped here (the
    // release artifact stays byte-identical to a source with them removed);
    // the test runner reads them back through
    // `compile_with_rv64im_and_tests_at`.
    loop {
        state.skip_soft_separators();
        match state.current() {
            None => break,
            Some(Keyword(KwTy::Debug)) => parse_debug_section(state)?,
            // `include` is a hard keyword (plan §preprocess). The vm-level entry
            // records the path only — loading is the fitshc loader's job
            // (include.rs splices before the vm sees the stream).
            Some(Keyword(KwTy::Include)) => parse_include(state)?,
            Some(_) => {
                return fail!(
                    "{}unexpected token {} after contract/lockscript end (expected 'debug <name> {{ .. }}' or 'include \"path\"')",
                    state.pos_here(),
                    crate::lang::token_desc_opt(state.current())
                );
            }
        }
    }

    // current() treats an overshoot as EOF too. A successful parse ends exactly at EOF.
    debug_assert_eq!(state.idx, state.max);
    Ok(())
}

/// The per-block state reset a SECOND contract/lockscript block performs at
/// its opening (see the call site for the C9/D-S20 rationale).
fn reset_per_block_state(state: &mut ParseState) {
    state.struct_schemas_block.clear();
    state.contract = Contract::new();
    state.contract_name = String::new();
    state.lockscript_name = String::new();
    state.lockscript_leaves = Vec::new();
    state.lockscript_last_libs = Vec::new();
    state.libs = Vec::new();
    state.library_addrs = HashSet::new();
    state.inherit_addrs = HashSet::new();
    state.abst_signs = HashSet::new();
    state.userfunc_signs = HashSet::new();
    state.unit_fns = Vec::new();
    state.source_maps.clear();
    state.only_fn_source_body = None;
}

/// Block-opening phase of [`parse_top_level`]: name routing, the `{` and
/// the pre-parse tables every block of a contract/lockscript needs — the
/// unit-function scan, the D-S20 block struct table, the block-wide macro
/// collection, and this block's cross-contract call-check table.
fn open_contract_block(
    state: &mut ParseState,
    name: &str,
    is_lockscript: bool,
    block_table: crate::rt::HeaderCallTable,
) -> Ret<()> {
    state.in_lockscript = is_lockscript;
    if is_lockscript {
        state.lockscript_name = name.to_string();
    } else {
        state.contract_name = name.to_string();
    }
    // The name token was already consumed by `take_ident_name`.
    state.eat_partition('{')?;
    {
        let body_start = state.idx;
        let block_end = block_close_index(&state.tokens, body_start);
        let block_spans = state.spans.get(body_start..block_end).unwrap_or(&[]);
        state.unit_fns = super::collect::scan_unit_functions(
            &state.tokens[body_start..block_end],
            block_spans,
            state.file.as_deref(),
        )?;
        // build this block's struct table up front (macros-style)
        // so function bodies resolve struct names regardless of the
        // declaration's textual position (forward references).
        let mut decls = Vec::new();
        super::collect::scan_block_struct_decls(
            &state.tokens[body_start..block_end],
            body_start,
            &mut decls,
        );
        build_scope_structs(state, &decls)?;
    }
    // Plan §preprocess — macro collection runs AFTER `include` completes (the
    // loader spliced every fragment into this block's token range already)
    // and BEFORE any function body compiles. A block's macros are visible
    // block-wide regardless of textual position: a function declared
    // before a `define` expands it exactly like one declared after. The
    // old sequential law (a body only saw the macros declared above it)
    // is retired; `hygienize_locals` still receives the full avoid-name
    // set because every body compiles with this complete table.
    for (def, at) in collect_block_macros(
        state,
        state.idx,
        block_close_index(&state.tokens, state.idx),
    )? {
        if state.macros.iter().any(|m| m.name == def.name) {
            return Err(state.errf_at(at, format!("duplicate macro '{}'", def.name)));
        }
        // macros share the unit namespace with unit
        // functions and consts.
        if state.unit_fns.iter().any(|f| f.name == def.name) {
            return Err(err_unit_fn_redeclaration(state, at, "macro", &def.name));
        }
        state.macros.push(def);
    }
    state.call_table = block_table;
    Ok(())
}

/// Block-finish phase of [`parse_top_level`]: fold the parsed block into
/// its principal output (the compiled lockscript unit, or the contract +
/// source-map pair), in file order.
fn finish_principal_block(
    state: &mut ParseState,
    is_lockscript: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<()> {
    if is_lockscript {
        let compiled = super::lockscript::finish_lockscript(
            state.lockscript_name.clone(),
            std::mem::take(&mut state.lockscript_leaves),
            policy,
        )?;
        state
            .units_order
            .push(super::state::Principal::Lockscript(compiled.name.clone()));
        state.all_lockscripts.push(compiled);
        state.source_maps.clear();
    } else {
        let name = state.contract_name.clone();
        state
            .all_source_maps
            .push((name.clone(), state.source_maps.clone()));
        state
            .all_contracts
            .push((name.clone(), state.contract.clone()));
        state
            .units_order
            .push(super::state::Principal::Contract(name));
    }
    // unit bucketing: flush the finished block's address tables while
    // `is_lockscript` still names the block's kind (the flag resets
    // below, and the name fields alone cannot identify a finished
    // lockscript vs a stale contract name).
    state.flush_unit_addr_tables(is_lockscript);
    Ok(())
}

/// `debug <name> { .. }` — record the token range and skip the body.
fn parse_debug_section(state: &mut ParseState) -> Ret<()> {
    state.advance(); // `debug`
    let name = state
        .take_ident_name()
        .ok_or_else(|| state.expected_ident_error("debug section name"))?;
    let header_line = state.span_at(state.idx).map(|s| s.line).unwrap_or(0);
    // The name token was consumed by `take_ident_name`; the cursor sits on `{`.
    state.eat_partition('{')?;
    let body_start = state.idx;
    let mut depth = 1usize;
    while let Some(token) = state.current() {
        match token {
            Partition('{') => depth += 1,
            Partition('}') => {
                depth -= 1;
                if depth == 0 {
                    state.advance();
                    let body_end = state.idx - 1;
                    if state.debug_sections.iter().any(|sec| sec.name == name) {
                        return fail!("{}duplicate debug section '{}'", state.pos_here(), name);
                    }
                    state.debug_sections.push(super::state::DebugSectionRecord {
                        name,
                        body_start,
                        body_end,
                        header_line,
                    });
                    return Ok(());
                }
            }
            _ => {}
        }
        state.advance();
    }
    fail!(
        "{}debug section '{}' not closed (missing '}}')",
        state.pos_here(),
        name
    )
}

/// `include "path"` — record the path; loading is the CLI's job.
fn parse_include(state: &mut ParseState) -> Ret<()> {
    state.advance(); // `include`
    let line = state
        .span_at(state.idx.saturating_sub(1))
        .map(|s| s.line)
        .unwrap_or(0);
    let Some(crate::rt::Token::Bytes(path)) = state.current() else {
        return fail!("{}expected \"path\" after 'include'", state.pos_here());
    };
    let path = String::from_utf8(path.clone())
        .map_err(|_| format!("{}include path must be valid UTF-8", state.pos_here()).to_string())
        .map_err(sys::err)?;
    state.advance();
    state
        .includes
        .push(super::state::IncludeRecord { path, line });
    Ok(())
}

/// Golden C7: `pragma fitsh <version>` is an OPTIONAL comment-grade
/// directive. A missing pragma is no longer an error — every entry kind
/// compiles without it (the recorded `state.version` stays `None`, which no
/// consumer reads). When present it still parses and is version-checked as
/// before (minimal change: the directive's checks were kept, only the
/// mandatory presence rule retired).
fn parse_optional_pragma(state: &mut ParseState) -> Rerr {
    if !matches!(state.current(), Some(Keyword(KwTy::Pragma))) {
        return Ok(());
    }
    state.advance();

    match state.current() {
        Some(Identifier(id)) if id == "fitsh" => state.advance(),
        _ => return fail!("expected 'fitsh' after pragma"),
    }

    let version = parse_semver(state)?;
    check_pragma_version(state, version)?;
    state.version = Some(version);
    Ok(())
}

fn parse_u16_component(state: &mut ParseState, label: &str) -> Ret<u16> {
    let Some(Integer(n)) = state.current() else {
        return fail!("expected {} version number", label);
    };
    let n = u16::try_from(*n)
        .map_err(|_| format!("{} version number overflow", label))
        .map_err(sys::err)?;
    state.advance();
    Ok(n)
}

fn parse_version_dot(state: &mut ParseState) -> Rerr {
    match state.current() {
        Some(Keyword(KwTy::Dot)) => {
            state.advance();
            Ok(())
        }
        _ => fail!("expected '.' in fitsh version"),
    }
}

fn parse_semver(state: &mut ParseState) -> Ret<FitshVersion> {
    let major = parse_u16_component(state, "major")?;
    parse_version_dot(state)?;
    let minor = parse_u16_component(state, "minor")?;
    parse_version_dot(state)?;
    let patch = parse_u16_component(state, "patch")?;
    Ok(FitshVersion::new(major, minor, patch))
}

fn check_pragma_version(state: &mut ParseState, version: FitshVersion) -> Rerr {
    let current = FITSH_CURRENT_VERSION;
    if version.major != current.major {
        return fail!(
            "unsupported fitsh major version {}; compiler supports {}",
            version,
            current
        );
    }
    if version.minor > current.minor {
        return fail!(
            "fitsh source version {} requires newer compatible features; compiler supports {}",
            version,
            current
        );
    }
    if version.patch != current.patch {
        state.warnings.push(format!(
            "fitsh patch version {} differs from compiler {}; only equivalent optimization/formatting changes are expected",
            version,
            current
        ));
    }
    Ok(())
}

fn parse_optional_const_type(state: &mut ParseState) -> Ret<Option<ValueTy>> {
    if !matches!(state.current(), Some(Keyword(KwTy::Colon))) {
        return Ok(None);
    }
    state.advance();
    let token = state
        .current()
        .cloned()
        .ok_or_else(|| "expected const type after ':'".to_string())
        .map_err(sys::err)?;
    let Some(ty) = crate::lang::parse_const_value_ty(&token) else {
        return fail!(
            "{}const type invalid (expected u8/u16/u32/u64/u128/bytes/address/bool)",
            state.pos_here()
        );
    };
    state.advance();
    Ok(Some(ty))
}

/// One item of a `contract`/`lockscript` block's DOMAIN TABLE (plan §domain-table):
/// the rows are the top-level functions (incl. the `inline` / `rv64im`
/// forms), `const` and `library`; `define` macros are collected after
/// `include` completes and occupy no row; `inherit` is stored SEPARATELY as
/// the parent-contract list (`Contract::inh` — never a lib row). The call
/// slot indexes are fixed when a compile unit PROJECTS the table: user
/// slots ascend `0..=USER_SLOT_MAX` in `library` declaration order (the
/// on-chain contract lib table, `ContractSto.library`), 200 slots — the
/// compiler cap (the chain's own `SpaceCap::library = 64` and the tx
/// `AddrOrList` limit stay tighter). `lib <name> = <slot>` declarations are
/// a DEBUG-SEGMENT grammar only — never legal at contract top level: the
/// injected slot band (200..=255) and the harness names main/test do not
/// exist here.
fn parse_contract_body_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    state.skip_soft_separators();
    if matches!(state.current(), Some(Keyword(KwTy::Define))) {
        return parse_macro_definition(state);
    }
    // A struct declaration is schema only — zero artifact
    // bytes. The block's table was built up front at the block opening
    // (duplicate/redeclaration checks included); this arm re-parses the
    // declaration to consume its tokens at the sequential position.
    if matches!(state.current(), Some(Keyword(KwTy::Struct))) {
        let (_name, _fields) = parse_struct_decl(state)?;
        return Ok(());
    }
    match state.current() {
        Some(Keyword(KwTy::Const)) => parse_const_item(state, policy)?,
        Some(Keyword(KwTy::Deploy)) => {
            // `deploy { }` left the language: deploy options live
            // in the [deploy] section of fitsh.toml instead.
            return fail!(
                "{}'deploy {{ }}' is no longer part of the fitsh language; put deploy options \
                 (fee, nonce, protocol_cost, construct_argv, periods) in the [deploy] section of \
                 a fitsh.toml next to (or above) the contract",
                state.pos_here()
            );
        }
        // plan §domain-table: `lib <name> = <slot>` is a debug-segment declaration
        // (the injected slot band and the harness names live there). A
        // contract block projects its `library` rows to user slots at
        // compile time — the slot numbers are never written in contract
        // source. (Inside function bodies the standalone `lib` statement
        // keeps its own law — `parse_lib_stmt`.)
        Some(Keyword(KwTy::Lib)) => {
            return fail!(
                "{}'lib <name> = <slot>' declarations belong to debug segments only; contract lib rows are 'library [Names]' lines and their call slots \
                 are fixed at projection (0.. ascending), never written in source",
                state.pos_here()
            );
        }
        Some(Keyword(KwTy::Library)) => parse_library_item(state, policy)?,
        Some(Keyword(KwTy::Inherit)) => parse_inherit_item(state, policy)?,
        Some(Keyword(KwTy::Abstract)) => parse_abstract_hook_item(state, policy)?,
        Some(Keyword(KwTy::Function)) => parse_function_item(state, policy)?,
        Some(token) => {
            return fail!(
                "{}unexpected token {} in contract body",
                state.pos_here(),
                crate::lang::token_desc(token)
            );
        }
        None => {
            // an EOF here is almost always an unclosed brace
            // (E02: the message used to be the bare, misleading
            // `unexpected EOF while parsing contract body`). Diagnose the
            // imbalance from the whole token stream.
            let (open, close) = super::state::brace_balance(&state.tokens);
            let at = state.pos_here();
            if open > close {
                return fail!(
                    "{}unexpected EOF while parsing contract body; {} '{{' never \
                     closed ({} '{{' vs {} '}}') — a function body or the \
                     contract block is missing its closing '}}'",
                    at,
                    open - close,
                    open,
                    close
                );
            }
            return fail!("{}unexpected EOF while parsing contract body", at);
        }
    }
    Ok(())
}

/// The unit-namespace gate shared by the const / library /
/// macro-collection sites: `{kind}` is already declared as a unit function
/// or inline helper of this unit. One wording, three kinds.
fn err_unit_fn_redeclaration(state: &ParseState, at: usize, kind: &str, name: &str) -> sys::Error {
    state.errf_at(
        at,
        format!(
            "redeclaration: {kind} '{name}' is already declared as a function or \
             inline function of this unit"
        ),
    )
}

/// The task 9 address-slot gate shared by the library / inherit sites:
/// `{kind}` is already declared as a const (an address slot and a value
/// slot may not share a name). One wording, two kinds.
fn err_const_slot_redeclaration(
    state: &ParseState,
    at: usize,
    kind: &str,
    name: &str,
) -> sys::Error {
    state.errf_at(
        at,
        format!(
            "redeclaration: {kind} '{name}' is already declared as a const of this \
             unit (an address slot and a value slot may not share a name)"
        ),
    )
}

/// in `fitshc fn` inspection mode a declaration that is not the target
/// function is skipped whole (the pre-scan tables already carry its
/// signature; errors in other functions cannot block inspecting the
/// target). Returns true when the cursor jumped (the caller returns Ok).
fn skip_decl_unless_target(
    state: &mut ParseState,
    peek: fn(&[crate::rt::Token], usize) -> Option<String>,
    skip: fn(&[crate::rt::Token], usize) -> usize,
) -> bool {
    if let Some(only) = state.only_fn.as_deref() {
        let name = peek(&state.tokens, state.idx);
        if name.as_deref() != Some(only) {
            state.idx = skip(&state.tokens, state.idx);
            return true;
        }
    }
    false
}

/// One `const` declaration of a contract/lockscript block (the value face,
/// the value-less override/placeholder face, and the namespace/cap checks).
fn parse_const_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    // Parse top-level const: const NAME = VALUE
    state.advance(); // consume 'const'
    let name_at = state.idx; // anchor for const-check diagnostics (DEF-h1-1)
    let name = state
        .take_ident_name()
        .ok_or_else(|| state.expected_ident_error("const name"))?;
    let explicit_ty = parse_optional_const_type(state)?;
    // the slot's declared type — `Some` with
    // a `: T` annotation or (annotation-less) a face that pins one
    // type (suffix / typed expression); `None` for the bare
    // unsuffixed spelling whose override law stays whole-uint-cluster
    // (no single declared width → the slot is not burnable). Same
    // derivation source as `default_override_ty` below.
    let mut inferred_declared: Option<ValueTy> = None;

    // PLAN §value: the initial value is OPTIONAL (`const NAME: ty`) — the
    // value comes from the override chain (fitsh.toml [const] <
    // state.json `const`/`addr` < CLI --const); the parse fails only
    // when no source provides one. A written initial value stays the
    // lowest-priority default (an override of the same name replaces
    // it).
    //
    // A written value is a full constant
    // EXPRESSION — integer arithmetic / shift / bitwise ops over
    // bare literals and earlier consts (the shared C3 folder, same
    // width law), the `++` bytes chain, or a plain literal. The
    // expression evaluates NOW; the const's stored node is its
    // single folded face.
    let literal = if let Some(Keyword(KwTy::Assign)) = state.current() {
        state.advance();

        let base = state.idx;
        let toks = &state.tokens[state.idx..state.max];
        let consts = state.consts.clone();
        let (mut expr, consumed) = crate::lang::parse_const_expr(
            toks,
            &consts,
            |off, msg| state.errf_at(base + off, msg),
            policy,
        )?;
        state.idx = base + consumed;
        // definition-dependency gate: every const this definition
        // folded in by name gains a definition dependent — the burn
        // slot gate refuses it (a binding would not reach the
        // dependent's fold; the recompile road refolds it).
        state
            .const_def_dep_names
            .extend(expr.def_dep_names.iter().cloned());
        // Override inference rides the expression's own face: the
        // bare-unsuffixed-int spelling keeps the whole-uint-cluster
        // law (`inferred_const_override_ty`'s Integer/Character
        // answer), every other face pins its produced family.
        let default_override_ty = if expr.bare_unsuffixed_int {
            Some(DefaultOverrideTy::UintCluster)
        } else {
            Some(DefaultOverrideTy::Pinned(expr.value.ty()))
        };
        if !expr.bare_unsuffixed_int {
            inferred_declared = Some(expr.value.ty());
        }
        // Same declared-type face as the plain-literal path
        // (parse_const_literal): the WRITTEN default is checked
        // against its annotation BEFORE an override replaces it —
        // an ill-typed default fails even when a chain layer would
        // overwrite it (Golden C4).
        if let Some(ty) = explicit_ty {
            // DEF-h1-1: the same-cluster / width check answers at the
            // const declaration (name token) — the one anchor the
            // plain-literal and override faces share, so the C4
            // byte-equality law survives the position prefix.
            expr.node = crate::lang::cast_const_node_same_cluster(expr.node, ty, policy)
                .map_err(|e| state.errf_at(name_at, e.to_string()))?;
            expr.display = format!("{} as {}", expr.display, ty.name());
        }
        let mut literal = crate::lang::ConstLiteral {
            node: expr.node,
            display: expr.display,
        };
        if let Some((_, over)) = state.const_overrides.iter().find(|(n, _)| n == &name) {
            literal.node = apply_const_override(explicit_ty, default_override_ty, over, policy)
                .map_err(|e| state.errf_at(name_at, e.to_string()))?;
        }
        literal
    } else {
        // A value-less const MUST declare its
        // type — the declared width is what a burn binding's compat
        // check and the placeholder value (numeric 0 / false /
        // empty bytes / placeholder address) ride.
        if explicit_ty.is_none() {
            return fail!(
                "{}const '{}' has no default value and no type annotation \
                     (a value-less const must declare its type — \
                     write `const {name}: u64`)",
                state.pos_here(),
                name
            );
        }
        let overridden = state.const_overrides.iter().find(|(n, _)| n == &name);
        let (over, is_placeholder) = match overridden {
            Some((_, over)) => (over.clone(), false),
            None if state.placeholder_missing_consts => {
                // template-compile mode bakes
                // the burn placeholder face (numeric 0 / false / empty
                // bytes / version-1 placeholder address — the same
                // construction `apply_const_override` gives a real
                // binding, so the template and the burned artifact
                // stay byte-law compatible). Everywhere else (flag
                // off) the missing value stays the directed error.
                let ty = explicit_ty.expect("typed by the value-less guard above");
                match super::burn::placeholder_const_override(ty, policy) {
                    Some(p) => {
                        // the unbound-placeholder gate's
                        // input (BurnSources.placeholder_consts).
                        state.placeholder_consts.push(name.clone());
                        (p, true)
                    }
                    None => {
                        return fail!(
                            "{}const '{}' has no initial value and its type carries \
                                 no burn placeholder (internal: value-less consts must \
                                 declare a scalar type)",
                            state.pos_here(),
                            name
                        );
                    }
                }
            }
            None => {
                return fail!(
                    "{}const '{}' has no initial value and no override provides one \
                         (set [const] {name} = … in fitsh.toml, pass --const {name}=…, \
                         or add a state.json const/addr entry)",
                    state.pos_here(),
                    name
                );
            }
        };
        crate::lang::ConstLiteral {
            node: apply_const_override(explicit_ty, None, &over, policy)
                .map_err(|e| state.errf_at(name_at, e.to_string()))?,
            display: if is_placeholder {
                format!("placeholder({name})")
            } else {
                format!("override({name})")
            },
        }
    };

    if state.consts.iter().any(|(n, _)| n == &name) {
        return fail!("{}duplicate const '{}'", state.pos_here(), name);
    }
    // A value slot and an address slot of
    // one unit may not share a name — the binding table matches by
    // slot name, so one name naming both kinds is a redeclaration.
    if state.addr_slot_names.iter().any(|n| n == &name) {
        return fail!(
            "{}redeclaration: const '{}' is already declared as a library/inherit \
                 slot of this unit (a value slot and an address slot may not share a \
                 name)",
            state.pos_here(),
            name
        );
    }
    // consts share the unit namespace with functions
    // and inline helpers — a repeat across kinds is a redeclaration.
    if state.unit_fns.iter().any(|f| f.name == name) {
        return Err(err_unit_fn_redeclaration(state, state.idx, "const", &name));
    }
    state.consts.push((name.clone(), literal.node));
    // parallel declared-type sidecar (see the field doc).
    state
        .const_declared_tys
        .push((name, explicit_ty.or(inferred_declared)));
    Ok(())
}
/// One `library [..]` row group: unit-namespace checks, the 200-slot cap,
/// duplicate name/address checks, and the projected lib table push.
fn parse_library_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    state.advance();
    let libs = parse_addr_list_kind(state, "library", policy)?;
    // lib bindings share the unit namespace.
    for (name, _) in &libs {
        if state.unit_fns.iter().any(|f| &f.name == name) {
            return Err(err_unit_fn_redeclaration(state, state.idx, "library", name));
        }
        // no value slot under the same
        // name (consts are file-level; see the const arm).
        if state.consts.iter().any(|(n, _)| n == name) {
            return Err(err_const_slot_redeclaration(
                state, state.idx, "library", name,
            ));
        }
        if !state.addr_slot_names.iter().any(|n| n == name) {
            state.addr_slot_names.push(name.clone());
        }
    }
    for (name, addr) in libs {
        // plan §domain-table: the projected lib table tops at 200 user
        // slots (0..=199) — a compile error beyond the cap.
        if state.libs.len() > usize::from(USER_SLOT_MAX) {
            return fail!(
                "{}too many contract libraries: the projected lib table tops at {} \
                     user slots (0..={}; chain caps are tighter still)",
                state.pos_here(),
                usize::from(USER_SLOT_MAX) + 1,
                USER_SLOT_MAX
            );
        }
        // each library name binds once per contract block —
        // a same-name second binding would leave two entries under one
        // name (the binding lookup silently picking one).
        if state.libs.iter().any(|(n, _)| n == &name) {
            return fail!(
                "{}duplicate library '{}': each library name binds once per contract block",
                state.pos_here(),
                name
            );
        }
        if !state.library_addrs.insert(addr) {
            return fail!(
                "{}duplicate library address {}",
                state.pos_here(),
                addr.to_readable()
            );
        }
        // libidx is 0-based order
        state.libs.push((name, addr));
        if !state.in_lockscript {
            state.contract = state.contract.clone().lib(addr, policy);
        }
    }
    Ok(())
}
/// One `inherit [..]` row group: contract-only, namespace/cap/duplicate
/// checks, and the parent-contract push.
fn parse_inherit_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    if state.in_lockscript {
        return fail!(
            "{}'inherit' is not allowed in a lockscript",
            state.pos_here()
        );
    }
    state.advance();
    let inherit_list = parse_addr_list_kind(state, "inherit", policy)?;
    for (name, _) in &inherit_list {
        if state.consts.iter().any(|(n, _)| n == name) {
            return Err(err_const_slot_redeclaration(
                state, state.idx, "inherit", name,
            ));
        }
    }
    for (name, addr) in inherit_list {
        if state.inherit_addrs.len() >= u8::MAX as usize {
            return fail!(
                "{}too many inherit contracts: max {}",
                state.pos_here(),
                u8::MAX
            );
        }
        if !state.inherit_addrs.insert(addr) {
            return fail!(
                "{}duplicate inherit address {}",
                state.pos_here(),
                addr.to_readable()
            );
        }
        state.contract = state.contract.clone().inh(addr, policy);
        if !state.addr_slot_names.iter().any(|n| n == &name) {
            state.addr_slot_names.push(name.clone());
        }
        state.inherit_slots.push((name, addr));
    }
    Ok(())
}
/// One `abstract <name>(..) { .. }` hook: signature law, hook-table
/// identity checks, body acquisition, shared-body compile, and the
/// abstract-table registration.
fn parse_abstract_hook_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    if state.in_lockscript {
        return fail!(
            "{}'abstract' is not allowed in a lockscript",
            state.pos_here()
        );
    }
    // inspection mode skips abstract hooks whole — `fitshc fn`
    // targets functions; the hook stays in the source for the next
    // full compile to check.
    if state.only_fn.is_some() {
        state.idx = super::collect::skip_abstract_decl(&state.tokens, state.idx);
        return Ok(());
    }
    let decl_start = state.idx; // `abstract` keyword (signature anchor)
    state.advance(); // consume abstract

    let is_ircode = parse_optional_code_modifier(state, "abstract")?;
    // 'inline' never combines with 'abstract' — same
    // one-condition rule of the modifier pass.
    if matches!(state.current(), Some(Keyword(KwTy::Inline)))
        && matches!(state.tokens.get(state.idx + 1), Some(t) if t.ident_text().is_some())
    {
        return fail!(
            "{}modifier conflict: 'inline' cannot combine with 'abstract' \
                 (an abstract hook is never a spliceable unit function)",
            state.pos_here()
        );
    }

    let (name, args, ret_ty) = parse_func_sig(state)?;
    // CN23: `ref Struct` is not allowed in abstract
    // hook signatures (value-form structs are allowed, wire=Bytes).
    if let Some(shape) = state
        .sig_structs
        .params
        .iter()
        .flatten()
        .chain(state.sig_structs.ret.iter())
        .find(|s| s.is_ref())
    {
        return fail!(
            "{}abstract hook '{}': reference-form struct 'ref {}' is not allowed \
                 in abstract hook signatures (use value-form \
                 '{}' instead)",
            state.pos_here(),
            name,
            shape.name(),
            shape.name()
        );
    }
    // Abstract hooks dispatch through the fixed hook table: a
    // parameter type cannot be omitted.
    if let Some((pname, _)) = args.iter().find(|(_, t)| t.is_none()) {
        return fail!(
            "{}abstract '{}' parameter '{}' cannot omit its type",
            state.pos_here(),
            name,
            pname
        );
    }
    // return type must be integer error code if declared
    if let Some(rty) = ret_ty {
        let ok = matches!(
            rty,
            ValueTy::U8 | ValueTy::U16 | ValueTy::U32 | ValueTy::U64 | ValueTy::U128
        );
        if !ok {
            return fail!(
                "{}abstract '{}' return type must be integer (error code)",
                state.pos_here(),
                name
            );
        }
    }
    // parse body for abstract code (body acquisition: inline `{ .. }`
    // wins, a bodyless declaration takes the external `.fi` body — see
    // `parse_func::take_decl_body_tokens`)
    let (body_tokens, body_spans, body_file): (Vec<_>, Vec<_>, Option<String>) =
        super::parse_func::take_decl_body_tokens(state, decl_start, &name, true, policy)?;
    let aid = AbstCall::from_name(&name).map_err(|e| sys::err(e.to_string()))?;
    // validate param types
    let expect = aid.param_types();
    if expect.len() != args.len() {
        return fail!(
            "{}abstract '{}' params length mismatch: expected {}, got {}",
            state.pos_here(),
            name,
            expect.len(),
            args.len()
        );
    }
    for (i, (_, ty)) in args.iter().enumerate() {
        let ty = ty.unwrap_or(ValueTy::Nil);
        if ty != expect[i] {
            return fail!(
                "{}abstract '{}' param {} type mismatch: expected {:?}, got {:?}",
                state.pos_here(),
                name,
                i,
                expect[i],
                ty
            );
        }
    }

    // compile abstract body using shared compile function
    let typed_args: Vec<(String, ValueTy)> = args
        .iter()
        .map(|(n, t)| (n.clone(), t.expect("abstract parameters are typed")))
        .collect();
    let mut env = state.struct_env_for_sig(args.len());
    // An abstract hook runs inside the inheriting instance. Only L3
    // guards internal framed entries.
    env.framed_entry = state.guard_level.framed_entry_arming(false);
    let body = BodyOptions {
        hosts: state.hosts,
        args: typed_args,
        libs: &super::compile_body::libs_to_slot_entries(&state.libs),
        consts: &state.consts,
        macros: &state.macros,
        spans: &body_spans,
        file: body_file.as_deref().or(state.file.as_deref()),
        call_table: Some(&state.call_table),
        unit_fns: state.unit_fns.clone(),
        assert_mode: state.assert_lines.into(),
        require_as_assert: state.require_as_assert,
        structs: Some(&env),
        ..Default::default()
    }
    .compile(body_tokens, is_ircode, policy)?;
    state.warnings.extend(body.parsed.warnings);
    state.burn_records.push((
        state.contract_name.clone(),
        super::burn::FuncCodeTarget::Abst(aid),
        state.burn_references(body.parsed.references),
    ));
    let source_map = body.parsed.source_map;
    let abst = Abst::new(aid).compiled(body.code)?;
    if !state.abst_signs.insert(aid.as_u8()) {
        return fail!("duplicate abstract '{}'", name);
    }
    state.contract = state.contract.clone().syst(abst);
    state
        .source_maps
        .push((format!("abstract::{}", name), source_map));
    Ok(())
}
/// One `function` declaration of a contract/lockscript block: the inline
/// helper dispatch, the rv64im branch, or the plain user function branch
/// (duplicate-signature check, leaf/contract routing, line capture).
fn parse_function_item(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    // `function inline name(..) { .. }` — the inline helper
    // dispatch (same identifier-convention pair as `function rv64im`
    // below). `inline` only routes here when a name follows it; a
    // function actually named "inline" falls through to the plain
    // parse and is rejected there (reserved modifier shape).
    if super::collect::is_unit_helper_head(&state.tokens, state.idx) {
        return parse_inline_function(state);
    }
    let next_is_rv64im = matches!(state.tokens.get(state.idx + 1), Some(Keyword(KwTy::Rv64im)));
    if next_is_rv64im {
        if state.in_lockscript {
            return fail!(
                "{}'function rv64im' is not allowed in a lockscript",
                state.pos_here()
            );
        }
        // A non-target rv64im declaration is skipped whole in
        // inspection mode — no external container bytes are demanded
        // for kernels `fitshc fn` is not looking at.
        if skip_decl_unless_target(
            state,
            super::collect::peek_rv64im_func_name,
            super::collect::skip_rv64im_decl,
        ) {
            return Ok(());
        }
        state.advance();
        take_rv64im_func(state, policy)?;
    } else {
        let fn_kw_idx = state.idx;
        // every function but the only_fn target only registers
        // its signature (the pre-scan tables already carry it) —
        // its body is skipped, so errors in other functions cannot
        // block inspecting the target.
        if skip_decl_unless_target(
            state,
            super::collect::peek_plain_func_name,
            super::collect::skip_plain_func_decl,
        ) {
            return Ok(());
        }
        let (func, smap, name) = parse_function(state, true, policy)?;
        let sign = calc_func_sign(&name);
        if !state.userfunc_signs.insert(sign) {
            return fail!(
                "{}duplicate function '{}' signature",
                state.pos_here(),
                name
            );
        }
        if state.in_lockscript {
            let codeconf = crate::rt::CodeConf::parse(func.codeconf_raw())
                .map_err(|e| sys::err(e.to_string()))?;
            state
                .lockscript_leaves
                .push(super::lockscript::PendingLockscriptLeaf {
                    name: name.clone(),
                    lockbox: func.lockbox_bytes(),
                    codeconf,
                    libs: std::mem::take(&mut state.lockscript_last_libs),
                });
            state.source_maps.push((name, smap));
        } else {
            state.contract = state.contract.clone().func(func);
            state.source_maps.push((name, smap));
        }
        // the target's declaration line range (entry-file
        // spans): first token of `function ...` through the token
        // before the current index (the body's closing `}`).
        if state.only_fn.is_some() {
            let from = state.span_at(fn_kw_idx).map(|s| s.line);
            let to = state
                .idx
                .checked_sub(1)
                .and_then(|i| state.span_at(i).map(|s| s.line));
            if let (Some(f), Some(t)) = (from, to) {
                state.only_fn_lines = Some((f, t));
            }
        }
    }
    Ok(())
}

/// D-S20 pre-build: parse every declaration range of one scope and resolve
/// the group against the outer (file-level) table. Cursor jumps make each
/// declaration's grammar errors report at their own source position; the
/// resolved schemas land in the scope's table.
fn build_scope_structs(
    state: &mut ParseState,
    decls: &[super::collect::StructDeclRange],
) -> Ret<()> {
    if decls.is_empty() {
        return Ok(());
    }
    let outer = state.struct_schemas_file.clone();
    let file_level = decls[0].file_level;
    let group = resolve_scope_struct_table(state, decls, &outer, !file_level)?;
    if file_level {
        state.struct_schemas_file = group;
    } else {
        state.struct_schemas_block = group;
    }
    Ok(())
}

/// The shared core of the D-S20 scope-table builds: duplicate check, parse
/// every declaration range (cursor jumps keep each grammar error at its own
/// position), the no-shadow law for block scopes, and group resolution
/// against `outer`. Used by the sequential builder (`build_scope_structs`)
/// and the kernel pre-lowering path (`kernel_struct_env_for_kernel`).
fn resolve_scope_struct_table(
    state: &mut ParseState,
    decls: &[super::collect::StructDeclRange],
    outer: &std::collections::HashMap<String, std::rc::Rc<crate::ir::StructSchema>>,
    block_scope: bool,
) -> Ret<std::collections::HashMap<String, std::rc::Rc<crate::ir::StructSchema>>> {
    super::collect::check_struct_dup(decls)?;
    if !block_scope {
        super::collect::check_struct_shadow(&[], decls)?;
    }
    let mut pairs: Vec<(String, Vec<crate::ir::StructField>)> = Vec::new();
    let saved = state.idx;
    for d in decls {
        state.idx = d.at;
        let (name, fields) = parse_struct_decl(state)?;
        pairs.push((name, fields));
    }
    state.idx = saved;
    if block_scope {
        // D-S20 no-shadow law: a block declaration may not reuse a
        // file-level name. (Same-name across two BLOCKS is legal — the
        // block table resets per block.)
        let file_names: Vec<&str> = outer.keys().map(|s| s.as_str()).collect();
        for d in decls {
            if file_names.contains(&d.name.as_str()) {
                return Err(state.errf_at(
                    d.at,
                    format!(
                        "redeclaration: struct '{}' is already declared at file level; a block \
                         declaration never shadows the file-level table",
                        d.name
                    ),
                ));
            }
        }
    }
    let (group, schema_warnings) = crate::ir::struct_schema::resolve_struct_group_with_warnings(
        &pairs, outer,
    )
    .map_err(|e| {
        // Attach the position of the declaration the message names (the
        // messages all quote `struct '<name>'`); fall back to the scope's
        // first declaration.
        let msg = e.to_string();
        let at = decls
            .iter()
            .find(|d| msg.contains(&format!("'{}'", d.name)))
            .map(|d| d.at)
            .unwrap_or(decls[0].at);
        state.errf_at(at, msg)
    })?;
    // Zero-byte schema advisories (C1/D2-a oversized-struct note,
    // C10 static half) surface through the ParseState warning list. The
    // kernel pre-lowering path resolves into its own local ParseState —
    // those warnings stay local; the sequential main path still emits them.
    state.warnings.extend(schema_warnings);
    Ok(group)
}

/// the struct table a native rv64im kernel body sees,
/// under the real D-S20 scope law — the audit prototype's
/// merged single table corrected. The CLI kernel pre-lowering path
/// (`fitshc build` / `single_body_kernel`) has no `ParseState` scope, only
/// the file's token stream, so the law is replayed from tokens:
///
///   * the FILE-LEVEL table (shared across every block, forward references
///     resolve — `scan_unit_structs` pre-scan + parse + resolve against an
///     empty outer table), plus
///   * the table of THE ONE contract/lockscript block that declares the
///     kernel (`function rv64im <kernel>` at the block's top level): its
///     own duplicate check, the no-shadow check against the file table,
///     and group resolution against the file table.
///
/// Same-name declarations in two DIFFERENT blocks stay legal (each block
/// owns its namespace — the audit merge would have collided them); a
/// same-name file+block pair is the D-S20 redeclaration error on both
/// paths. A kernel without an owning block (defensive — the sequential
/// parser never produces one) sees the file table only. A file without
/// declarations of the relevant scope yields an empty table — every
/// non-struct kernel compiles byte-identically to the mainline.
pub fn kernel_struct_env_for_kernel(
    tokens: &[crate::rt::Token],
    kernel: &str,
    guard_level: crate::lang::syntax::GuardLevel,
) -> Ret<super::compile_body::StructEnv> {
    indexed_kernel_env(
        tokens,
        &super::collect::scan_unit_structs(tokens)?,
        kernel,
        guard_level,
    )
}

pub(super) fn indexed_kernel_env(
    tokens: &[crate::rt::Token],
    scan: &super::collect::StructScan,
    kernel: &str,
    guard_level: crate::lang::syntax::GuardLevel,
) -> Ret<super::compile_body::StructEnv> {
    let mut state = ParseState::new(tokens.to_vec());
    let mut schemas =
        resolve_scope_struct_table(&mut state, &scan.file_decls, &Default::default(), false)?;
    let mut parameter = None;
    if let Some(&(scope, at, end)) = scan.kernels.get(kernel) {
        let local =
            resolve_scope_struct_table(&mut state, &scan.block_decls[scope], &schemas, true)?;
        schemas.extend(local);
        parameter = scan_kernel_param_type_name(&tokens[at..end]);
    }
    let mut env = super::compile_body::StructEnv {
        guard_level,
        schemas,
        ..Default::default()
    };
    apply_kernel_param_sideband(&mut env, parameter, kernel, guard_level)?;
    Ok(env)
}

/// the kernel parameter's L1 sideband —
/// a declared value-form struct parameter rides wire `Bytes` (the ABI is
/// unchanged) with its schema on `param_l1`, so the body's field chains
/// type through it; the ENTRY decode guard arms at **L3 only** (the
/// kernel-internal boundary — `framed_entry_arming(false)` gives L2's
/// external-only arming no effect on kernels). The schema flows through
/// the same `with_structs` channel as every other guard emission site, so
/// the injected `build_entry_decode_guard` sequence is the CURRENT main
/// terminal state (the C1 ≤255 total check + the C4 level dispatch + the
/// bool normalization).
fn apply_kernel_param_sideband(
    env: &mut super::compile_body::StructEnv,
    parameter: Option<String>,
    kernel: &str,
    guard_level: crate::lang::syntax::GuardLevel,
) -> Ret<()> {
    let Some(name) = parameter else {
        return Ok(());
    };
    let Some(schema) = env.schemas.get(&name).cloned() else {
        // the type grammar accepted an identifier that resolves to nothing
        // — the same authority error the value-form grammar gives
        return fail!(
            "rv64im kernel '{kernel}': parameter type '{name}' is not a declared \
             struct in scope (the value-form wire law)"
        );
    };
    env.param_l1 = vec![crate::ir::L1Ty::Struct(schema)];
    env.framed_entry = guard_level.framed_entry_arming(false);
    Ok(())
}

/// The declared type name of the kernel's single parameter, when it is a
/// bare identifier (the value-form struct shape — `k(p: Point)`). `bytes`
/// (the keyword) means a plain ABI param; the two-token `ref <Name>`
/// reference form stays grammar-rejected at the parser.
fn scan_kernel_param_type_name(body: &[crate::rt::Token]) -> Option<String> {
    use crate::rt::{KwTy, Token};
    let mut j = 2;
    while j < body.len() && !matches!(body.get(j), Some(Token::Partition('('))) {
        j += 1;
    }
    if j + 1 >= body.len() {
        return None;
    }
    let end = super::collect::skip_parens(body, j);
    let inner = body.get(j + 1..end.saturating_sub(1))?;
    // one parameter: `name : Type` — the tail after the colon; the
    // ABI law caps the list at one, so the FIRST ':' splits it
    let mut tail = inner;
    for (k, t) in inner.iter().enumerate() {
        // the tokenizer records `:` as Keyword(Colon) (the parser
        // accepts both spellings — parse_func's param loop)
        if matches!(t, Token::Partition(':')) || matches!(t, Token::Keyword(KwTy::Colon)) {
            tail = &inner[k + 1..];
            break;
        }
    }
    // the type: a single identifier token (a declared struct name —
    // resolution against the scope tables happens in the sideband
    // applier); keywords (`bytes`) and longer forms stay None
    if tail.len() == 1
        && let Some(name) = tail[0].ident_text()
    {
        return Some(name.to_string());
    }
    None
}

/// Parse `struct Name { field: type, .. }` at the cursor.
/// The declaration itself is schema-only (S1: zero artifact bytes). Fields
/// are `name: type` pairs, comma separated, trailing comma allowed; the
/// value-form field-type grammar is a scalar type keyword or a struct name
/// (`ref <Name>` fields are a directed D-S7/9.7 error; container keywords
/// are a directed D-S7/VM-check_scalar error). Non-empty enforcement and
/// duplicate-field checks happen at schema resolution (group build) so the
/// error names the declaration.
fn parse_struct_decl(state: &mut ParseState) -> Ret<(String, Vec<crate::ir::StructField>)> {
    state.advance(); // `struct`
    let name = state
        .take_ident_name()
        .ok_or_else(|| state.expected_ident_error("struct name"))?;
    state.eat_partition('{')?;
    let mut fields: Vec<crate::ir::StructField> = Vec::new();
    loop {
        state.skip_soft_separators();
        match state.current() {
            Some(Partition('}')) => {
                state.advance();
                break;
            }
            None => {
                return fail!(
                    "{}struct '{}' is not closed (missing '}}')",
                    state.pos_here(),
                    name
                );
            }
            _ => {}
        }
        let fname = state
            .take_ident_name()
            .ok_or_else(|| state.expected_ident_error("struct field name"))?;
        if !matches!(
            state.current(),
            Some(Keyword(KwTy::Colon)) | Some(Partition(':'))
        ) {
            return fail!(
                "{}expected ':' after struct field '{}' (a struct field is `name: type`)",
                state.pos_here(),
                fname
            );
        }
        state.advance();
        let ty = parse_struct_field_ty(state)?;
        fields.push(crate::ir::StructField { name: fname, ty });
    }
    Ok((name, fields))
}

/// One struct field's declared type (value-form grammar, D-S7):
/// a scalar type keyword, or a struct name (declaredness is validated at
/// schema resolution so forward references parse here).
fn parse_struct_field_ty(state: &mut ParseState) -> Ret<crate::ir::StructFieldTy> {
    use crate::value::ValueTy;
    match state.current().cloned() {
        Some(crate::rt::Token::Identifier(n)) | Some(crate::rt::Token::RawIdentifier(n)) => {
            state.advance();
            Ok(crate::ir::StructFieldTy::Nested(n))
        }
        Some(crate::rt::Token::Keyword(kw)) => {
            let scalar = match kw {
                KwTy::Bool => Some(ValueTy::Bool),
                KwTy::U8 => Some(ValueTy::U8),
                KwTy::U16 => Some(ValueTy::U16),
                KwTy::U32 => Some(ValueTy::U32),
                KwTy::U64 => Some(ValueTy::U64),
                KwTy::U128 => Some(ValueTy::U128),
                KwTy::Bytes => Some(ValueTy::Bytes),
                KwTy::Address => Some(ValueTy::Address),
                _ => None,
            };
            if let Some(ty) = scalar {
                state.advance();
                return Ok(crate::ir::StructFieldTy::Scalar(ty));
            }
            if kw == KwTy::Ref {
                return fail!(
                    "{}a struct field cannot be `ref <Name>`: the reference form never nests; nest the value form, or store the \
                     reference outside the struct",
                    state.pos_here()
                );
            }
            if matches!(kw, KwTy::List | KwTy::Map | KwTy::Tuple) {
                return fail!(
                    "{}a struct field cannot be a container or tuple: struct fields are \
                     fixed-width scalars, `bytes`, or nested fixed-width structs (the VM scalar slot law rejects containers)",
                    state.pos_here()
                );
            }
            let desc = crate::lang::token_desc(&crate::rt::Token::Keyword(kw));
            let desc = desc.trim_matches('\'');
            Err(state.err_here(format!(
                "unsupported struct field type {desc} — struct fields are scalar type \
                 keywords (bool/u8/u16/u32/u64/u128/address/bytes) or declared struct names; \
                 a field named after a keyword needs the backtick escape `{desc}`"
            )))
        }
        _ => fail!("{}struct field type format invalid", state.pos_here()),
    }
}

fn take_rv64im_func(state: &mut ParseState, policy: &chain_policy::ChainPolicy) -> Ret<()> {
    state.advance();
    let (func, name) = parse_rv64im_function(state, policy)?;
    let sign = calc_func_sign(&name);
    if !state.userfunc_signs.insert(sign) {
        return fail!(
            "{}duplicate rv64im function '{}' signature",
            state.pos_here(),
            name
        );
    }
    state.contract = state.contract.clone().func(func);
    Ok(())
}

/// Parse one `define name($params) { body }` from the token stream at
/// absolute index `at`. Returns the definition and the index past its
/// closing brace. Shared by the per-block pre-collection (the sole
/// collector) and the sequential walker (which only re-validates the shape
/// and consumes the tokens).
fn parse_macro_def_tokens(state: &ParseState, at: usize) -> Ret<(MacroDef, usize)> {
    let mut i = at;
    i += 1; // `define`
    let name = match state.tokens.get(i).and_then(|t| t.ident_text()) {
        Some(text) => text.to_string(),
        None => return Err(state.errf_at(i, "expected macro name after 'define'")),
    };
    i += 1;
    match state.tokens.get(i) {
        Some(Partition('(')) => i += 1,
        _ => return Err(state.errf_at(i, "expected '(' in macro definition")),
    }
    let mut params = Vec::new();
    loop {
        // Soft separators are normalized away by the tokenizer; a stray one
        // is tolerated for robustness (same as the old cursor walk).
        while matches!(state.tokens.get(i), Some(Partition(','))) {
            i += 1;
        }
        if matches!(state.tokens.get(i), Some(Partition(')'))) {
            i += 1;
            break;
        }
        let Some(Identifier(param)) = state.tokens.get(i) else {
            return Err(state.errf_at(i, "expected $-prefixed macro parameter"));
        };
        if !param.starts_with('$') || param.len() < 2 {
            return Err(state.errf_at(i, format!("macro parameter '{param}' must start with '$'")));
        }
        if params.contains(param) {
            return Err(state.errf_at(i, format!("duplicate macro parameter '{param}'")));
        }
        params.push(param.clone());
        i += 1;
        match state.tokens.get(i) {
            Some(Partition(',')) => i += 1,
            Some(Partition(')')) => {}
            _ => return Err(state.errf_at(i, "expected ',' or ')' in macro parameter list")),
        }
    }
    match state.tokens.get(i) {
        Some(Partition('{')) => i += 1,
        _ => return Err(state.errf_at(i, "expected '{{' to open the macro body")),
    }
    let mut body = Vec::new();
    let mut depth = 1usize;
    while i < state.max {
        match &state.tokens[i] {
            Partition('{') => depth += 1,
            Partition('}') => {
                depth -= 1;
                if depth == 0 {
                    return Ok((MacroDef { name, params, body }, i + 1));
                }
            }
            _ => {}
        }
        body.push(state.tokens[i].clone());
        i += 1;
    }
    Err(state.errf_at(i, "bracket mismatch in macro definition (missing '}')"))
}

/// Collect every `define` macro of one contract/lockscript block's token
/// range, before any function body of the block compiles (plan §preprocess).
/// Runs AFTER `include` completed — the loader already spliced every
/// fragment into the block's tokens, so an included fragment's macros join
/// the same block-wide table. A definition-shaped token sequence is exactly
/// `define <name> (`; nothing else in the language produces it, so the scan
/// cannot misfire inside function bodies.
fn collect_block_macros(
    state: &ParseState,
    start: usize,
    end: usize,
) -> Ret<Vec<(MacroDef, usize)>> {
    let mut out = Vec::new();
    let mut i = start;
    while i < end {
        if matches!(state.tokens.get(i), Some(Keyword(KwTy::Define)))
            && matches!(state.tokens.get(i + 1), Some(t) if t.ident_text().is_some())
            && matches!(state.tokens.get(i + 2), Some(Partition('(')))
        {
            let (def, next) = parse_macro_def_tokens(state, i)?;
            if out
                .iter()
                .any(|(m, _): &(MacroDef, usize)| m.name == def.name)
            {
                return Err(state.errf_at(i, format!("duplicate macro '{}'", def.name)));
            }
            out.push((def, i));
            i = next;
        } else {
            i += 1;
        }
    }
    Ok(out)
}

fn parse_macro_definition(state: &mut ParseState) -> Ret<()> {
    // Collection happened per block before any body compiled
    // (`collect_block_macros`); this sequential pass only validates the
    // definition's shape and consumes its tokens.
    let (_def, next) = parse_macro_def_tokens(state, state.idx)?;
    state.idx = next;
    Ok(())
}

enum DefaultOverrideTy {
    Pinned(ValueTy),
    UintCluster,
}

// the const-value token speller `inferred_const_override_ty` is gone —
// the RHS is now a full constant expression (`lang/const_expr.rs`), whose
// `bare_unsuffixed_int` / value face answers the same Pinned/UintCluster
// question inline at the const branch.

/// Plan §3.3 / D5 / Golden C4: a const override rides the SAME same-cluster
/// cast + value-range law as an ordinary const literal
/// (`compiler/src/lang/const_literal.rs::cast_const_node_same_cluster`): build the
/// node from the override kind, then run the unified same-cluster check + cast
/// builder against the declared type. Cross-cluster values (e.g. `bool` on
/// `: u64`) and range overflows (`300` on `: u8`) answer the exact same
/// compile-time error any ill-typed const literal gets — no override-specific
/// wording, and never a wider domain than source literals.
///
/// fsr/c9d review P10a: the node construction is `burn.rs`
/// [`const_override_to_node`] — the ONE builder the burn's region re-encode
/// uses, so the burned artifact and this recompile stay byte-identical by
/// construction (the differential law's two-sources-of-truth hazard is gone).
fn apply_const_override(
    explicit_ty: Option<ValueTy>,
    default_ty: Option<DefaultOverrideTy>,
    over: &super::state::ConstOverride,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Box<crate::FitIR>> {
    let node = super::burn::const_override_to_node(over, policy)
        .map_err(|e| sys::Error::fault(format!("const override: {e}")))?;
    if let Some(ty) = explicit_ty {
        return crate::lang::cast_const_node_same_cluster(node, ty, policy);
    }
    match default_ty {
        Some(DefaultOverrideTy::Pinned(ty)) => {
            crate::lang::cast_const_node_same_cluster(node, ty, policy)
        }
        Some(DefaultOverrideTy::UintCluster) => {
            if let Some(value) = crate::lang::ir_literal_value(node.as_ref(), policy)? {
                crate::lang::check_const_value_same_cluster(&value, ValueTy::U128, policy)?;
            }
            Ok(node)
        }
        None => Ok(node),
    }
}

/// `library` / `inherit` address lists. `kind` labels diagnostics.
///
/// Each entry is `Name` or `Name: <contract address>` (inline address, plan
/// the slot's source-level default). Name-only entries resolve
/// from `addr_overrides` (fitsh.toml `[addr]`, `--addr`, test Names); an
/// override binding the same name also wins over an inline default (the burn
/// binding precedence, plan task 9). Simulation (`sim_addrlist`) may still
/// emit a placeholder and record the name so the runner can deploy/load and
/// recompile — an inline address is a concrete default, so it never lands in
/// `unresolved_addr_names`. An inline address must be a contract-type
/// address (compile-time check). Same-table duplicates — inline vs inline,
/// or inline vs a name resolving to the same address — are rejected by the
/// `*_addrs` sets at the call sites, since every entry flows through this
/// one list.
pub(super) fn parse_addr_list_kind(
    state: &mut ParseState,
    kind: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<(String, field::Address)>> {
    let kind_label = if kind.is_empty() { "lib/inherit" } else { kind };
    state.eat_partition('[')?;
    let mut list = vec![];
    loop {
        state.skip_soft_separators();
        if let Some(Partition(']')) = state.current() {
            state.advance();
            break;
        }
        let name = state
            .take_ident_name()
            .ok_or_else(|| state.expected_ident_error(&format!("{kind_label} name")))?;
        // `Name: <contract address>` — the inline address slot (plan task
        // 11): parsed and shape-checked here, used as the source-level
        // default unless an addr_override binds the same name.
        let inline = if matches!(state.current(), Some(Keyword(KwTy::Colon))) {
            state.advance();
            match state.current() {
                Some(Address(a)) => {
                    let a = *a;
                    if !policy.is_contract(&a) {
                        return fail!(
                            "{}inline address {} for {} '{}' is not a contract address: \
                             {} slots take contract-type addresses only",
                            state.pos_here(),
                            a.to_readable(),
                            kind_label,
                            name,
                            kind_label
                        );
                    }
                    state.advance();
                    Some(a)
                }
                _ => {
                    return fail!(
                        "{}expected a contract address after '{}:' \
                         (write {} [{}: <contract address>])",
                        state.pos_here(),
                        kind_label,
                        kind_label,
                        name
                    );
                }
            }
        } else {
            None
        };

        let addr = if let Some((_, over)) = state.addr_overrides.iter().find(|(n, _)| n == &name) {
            // D3 ruling (2026-12-07): an override for an address slot is
            // user input too — validate the contract version HERE so a
            // non-contract value is a directed error instead of reaching
            // `Contract::lib()/inh()`'s unwrap. CLI `--addr` and fitsh.toml
            // `[addr]` already validate; this also covers the value-road
            // (`[const]/--const` Address) and test-front overrides.
            if !policy.is_contract(over) {
                return fail!(
                    "{}address for {} '{}' is not a contract address: {} — {} slots take \
                     contract-type addresses only",
                    state.pos_here(),
                    kind,
                    name,
                    over.to_readable(),
                    kind_label
                );
            }
            *over
        } else if let Some(a) = inline {
            a
        } else if state.sim_addrlist {
            let seed = state.unresolved_addr_names.len() as u64 + 1;
            let mut payload = [0u8; 20];
            payload[..8].copy_from_slice(&seed.to_be_bytes());
            let ph = policy.derive_contract(payload)?;
            state
                .unresolved_addr_names
                .push((kind.to_string(), name.clone()));
            ph
        } else {
            return fail!(
                "{}no address for {} '{}' (write inline {} [{}: <contract address>], \
                 or set [addr] {} = \"…\" in fitsh.toml, or pass --addr {}=…)",
                state.pos_here(),
                kind,
                name,
                kind,
                name,
                name,
                name
            );
        };

        // wire-C (plan task 11's record face): the SOURCE spelling decides
        // the default_addr face — an inline address is the source default
        // (`Some`), a name-only slot has none (`None`). An override binding
        // supplies the value but never a default. PER-BLOCK scope (fsr/c9d
        // review D6): `flush_unit_addr_tables` takes this map into the
        // per-unit sidecar at the block's completion, so a later block
        // re-declaring the same name with a different spelling never
        // rewrites an earlier unit's face.
        state
            .inline_addr_slots
            .insert(name.clone(), inline.is_some());
        list.push((name, addr));
        state.skip_soft_separators();
    }
    Ok(list)
}
