//! compile a `call { .. }` body into main-call bytecode.
//!
//! The body is not a contract function; it is the payload of a
//! ContractMainCall transaction. Differences from a normal function body:
//!
//! - `<name>.f()` / `<name>:f()` / `<name>::f()` resolve through lib bindings the runner
//!   injects up front (`lib <name> = <slot>[: <address>]`): an ascending
//!   binding's slot is its address-list position (the runner builds the
//!   addrlist in the same order); the harness' injected slots (`test` 254 /
//!   `main` 255 — plan §domain-table) ride their fixed band values and are answered
//!   by the host redirect, never by an addr-table entry.
//! - `assert <condition>` emits `require <line>, <condition>`. Test roots
//!   also record the instruction offset so the runner can distinguish an
//!   assertion from an explicit require carrying the same number.
//! - The body ends under the SAME rule every function body uses
//!   (TESTRT §function-body-ending): when it has no trailing terminator the compiler
//!   appends `end` (which returns Nil, so the main-call zero-return check
//!   `check_vm_return_value` still passes). A hand-written `return` is no
//!   longer a compile error: a non-zero return value is rejected by the
//!   on-chain entry (`zero_return_reject_detail`), not by the compiler.

use std::collections::BTreeMap;

use field::Address;
use sys::Ret;

use super::compile_body::{BodyEntry, BodyOptions, BytecodeBody};
use crate::lang::syntax::AssertMode;
use crate::rt::Token;
use crate::rt::Token::*;
use crate::rt::{KwTy, TokenSpan};

/// One injected lib binding: `lib <name> = <slot>[: <address>]`. The slot is
/// the CALLEXT immediate the compiled body encodes for this name (plan
/// §domain-table: the index is fixed at unit projection). Ascending bindings pass
/// the list position (`slot` = position mirrors the transaction addrlist
/// one-to-one); the harness' injected slots ride their fixed band values
/// (`main` = 255, `test` = 254 — answered by the host redirect, never by a
/// lib_table entry).
#[derive(Debug, Clone)]
pub struct CallBodyLib {
    pub name: String,
    /// The CALLEXT immediate this binding resolves to.
    pub slot: u8,
    /// `None` for the addrlist dummy at slot 0 (the `by` account): the
    /// binding exists only to keep CALLEXT slots aligned with the addrlist,
    /// and for the redirect-backed injected slots (no address anywhere).
    pub addr: Option<Address>,
}

/// Rewrite every statement-level `assert` into `require <line>, ..`.
/// The line number comes from the assert token's span (its file is known to
/// the caller). Returns the rewritten token stream plus a parallel span table
/// (synthesized tokens carry `TokenSpan::NONE`).
///
/// Test roots and main-call templates use the same source-line encoding.
/// The line uses its natural integer width because widening it changes
/// transaction bytes and gas costs. A business error may carry that same
/// number, so a numeric value alone does not identify the original source.
pub fn rewrite_asserts(tokens: &[Token], spans: &[TokenSpan]) -> Ret<(Vec<Token>, Vec<TokenSpan>)> {
    let mut out = Vec::with_capacity(tokens.len() + 4);
    let mut out_spans = Vec::with_capacity(tokens.len() + 4);
    let mut i = 0usize;
    while i < tokens.len() {
        let token = &tokens[i];
        if let Keyword(KwTy::Assert) = token {
            let line = spans
                .get(i)
                .copied()
                .map(|s| s.line)
                .filter(|l| *l != 0)
                .ok_or_else(
                    || "assert without a source position cannot be rewritten to `require <line>`",
                )
                .map_err(sys::err)?;
            out.push(Keyword(KwTy::Require));
            out.push(Token::Integer(line as u128));
            out.push(Partition(','));
            out_spans.push(TokenSpan::NONE);
            out_spans.push(TokenSpan::NONE);
            out_spans.push(TokenSpan::NONE);
            i += 1;
        } else {
            out.push(token.clone());
            out_spans.push(spans.get(i).copied().unwrap_or(TokenSpan::NONE));
            i += 1;
        }
    }
    Ok((out, out_spans))
}

/// Compile a call body to main-call bytecode.
///
/// `body_tokens` / `body_spans` are the tokens inside the call's `{ }`;
/// spans must carry real (file-global) line numbers — they become the
/// `require` line numbers. `libs` are the injected bindings in addrlist
/// order.
pub fn compile_call_body(
    body_tokens: &[Token],
    body_spans: &[TokenSpan],
    libs: &[CallBodyLib],
    consts: &[(String, Box<crate::FitIR>)],
    file: Option<&str>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    compile_call_body_unit(
        body_tokens,
        body_spans,
        libs,
        consts,
        file,
        Vec::new(),
        policy,
    )
}

/// [`compile_call_body`] with the
/// unit's spliceable functions injected — the call-body law (assert rewrite,
/// `end` completion, no empty-args prelude) plus splicing. The test
/// backend compiles test-root bodies (root + inline helpers) and main-call
/// templates through this entry, so both stay byte-shaped like the frozen
/// track's call bodies while bare-name calls into the unit splice.
pub fn compile_call_body_unit(
    body_tokens: &[Token],
    body_spans: &[TokenSpan],
    libs: &[CallBodyLib],
    consts: &[(String, Box<crate::FitIR>)],
    file: Option<&str>,
    unit_fns: Vec<crate::lang::SpliceFn>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    // Frozen-track entry: no struct table in scope (the test frontend's
    // struct-bearing units call `_structs` directly).
    compile_call_body_unit_structs(
        body_tokens,
        body_spans,
        libs,
        consts,
        file,
        unit_fns,
        &Default::default(),
        policy,
    )
}

/// Compile a call with the struct table provided by the test frontend.
/// The frontend has already expanded the section's macros.
pub fn compile_call_body_unit_structs(
    body_tokens: &[Token],
    body_spans: &[TokenSpan],
    libs: &[CallBodyLib],
    consts: &[(String, Box<crate::FitIR>)],
    file: Option<&str>,
    unit_fns: Vec<crate::lang::SpliceFn>,
    structs: &super::compile_body::StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    compile_call_unit(
        rewrite_asserts(body_tokens, body_spans)?,
        libs,
        consts,
        file,
        unit_fns,
        structs,
        AssertMode::Native,
        policy,
    )
    .map(|body| body.bytes)
}

/// Compile a test root and map each emitted assertion's REQ instruction
/// offset to the original keyword. Pass macro-expanded root and inline
/// bodies with their spans, before [`rewrite_asserts`]. Explicit requires
/// and aborts produce no map entries. The map is separate from the payload.
pub fn compile_call_body_unit_structs_with_sites(
    body_tokens: &[Token],
    body_spans: &[TokenSpan],
    libs: &[CallBodyLib],
    consts: &[(String, Box<crate::FitIR>)],
    file: Option<&str>,
    unit_fns: Vec<crate::lang::SpliceFn>,
    structs: &super::compile_body::StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Vec<u8>, BTreeMap<u32, TokenSpan>)> {
    let body = compile_call_unit(
        (body_tokens.to_vec(), body_spans.to_vec()),
        libs,
        consts,
        file,
        unit_fns,
        structs,
        AssertMode::TestRoot,
        policy,
    )?;
    let mut sites = BTreeMap::new();
    let codes = body.bytes;
    for site in body.assertions {
        let pc = u32::try_from(site.pc).map_err(|_| sys::err("assert offset exceeds u32"))?;
        let span = site.span;
        if codes.get(site.pc) != Some(&(crate::Bytecode::REQ as u8))
            || sites.insert(pc, span).is_some()
        {
            return Err(sys::err(format!(
                "invalid assertion offset {pc} in compiled root"
            )));
        }
    }
    Ok((codes, sites))
}

fn compile_call_unit(
    (tokens, spans): (Vec<Token>, Vec<TokenSpan>),
    libs: &[CallBodyLib],
    consts: &[(String, Box<crate::FitIR>)],
    file: Option<&str>,
    unit_fns: Vec<crate::lang::SpliceFn>,
    structs: &super::compile_body::StructEnv,
    assert_mode: AssertMode,
    policy: &chain_policy::ChainPolicy,
) -> Ret<BytecodeBody> {
    let lib_pairs: Vec<super::compile_body::LibSlotEntry> = libs
        .iter()
        .map(|l| (l.name.clone(), l.slot, l.addr))
        .collect();
    if lib_pairs.len() > u8::MAX as usize {
        return fail!("too many call-body libs: max {}", u8::MAX);
    }
    BodyOptions {
        libs: &lib_pairs,
        consts,
        spans: &spans,
        file,
        entry: BodyEntry::MainCall,
        unit_fns,
        assert_mode,
        structs: Some(structs),
        ..Default::default()
    }
    .bytecode(tokens, policy)
}
