//! `fitshc call` / `fitshc gas` driver bytecode.
//!
//! The driver is a main-call body compiled by `crate::vm::fitshc::call_body`:
//!
//! ```text
//! var __r = <name>.f(<args>)
//! log(0x<"fitshc.return" hex>, __r)
//! ```
//!
//! Pins (see the pinned-semantics section of T6): the call is always the Edit form
//! `<name>.f()` (CALLEXT — edit mode may read balances/env and call anything);
//! the log topic is the bytes literal `"fitshc.return"`; the runner prints
//! that log line as `return <value>`.

use crate::vm::Token;
use crate::vm::fitshc::call_body::{self, CallBodyLib};
use crate::vm::lang::TokenSpan;
use crate::vm::lang::Tokenizer;

pub const RETURN_TOPIC: &[u8] = b"fitshc.return";

/// Compile the `fitshc call <func> --args ..` driver.
///
/// `func` is a function name or `0x` + 8 hex digits (a 4-byte selector, the
/// form contractmaps emit for `.code` targets). `args_text` is the raw
/// `--args` value: empty = no arguments, otherwise comma-separated fitsh
/// literals (already source text — `100`, `0x01`, readable addresses); the
/// call syntax packs multiple arguments into one tuple by itself.
pub fn compile_driver(
    contract_name: &str,
    func: &str,
    args_text: &str,
    view: bool,
    libs: &[CallBodyLib],
    file: &str,
    policy: &chain_policy::ChainPolicy,
) -> Result<Vec<u8>, String> {
    let selector = normalize_selector(func)?;
    let sep = if view { ":" } else { "." };
    let topic = format!("0x{}", hex::encode(RETURN_TOPIC));
    let body = format!("var __r = {contract_name}{sep}{selector}({args_text})\nlog({topic}, __r)");
    let (tokens, _spans) = Tokenizer::new(body.as_bytes(), policy.clone())
        .parse_with_spans()
        .map_err(|e| format!("driver source: {e}"))?;
    // The driver is synthesized: spans carry no user positions, so asserts
    // cannot appear (none are emitted).
    let spans: Vec<TokenSpan> = tokens.iter().map(|_| TokenSpan::NONE).collect();
    let tokens: Vec<Token> = tokens;
    call_body::compile_call_body(&tokens, &spans, libs, &[], Some(file), policy)
        .map_err(|e| format!("driver compile: {e}"))
}

/// `<name>` → name selector; `0x11223344` → raw selector text `0x11223344`.
fn normalize_selector(func: &str) -> Result<String, String> {
    if let Some(hexpart) = func.strip_prefix("0x") {
        if hexpart.len() == 8 && hexpart.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Ok(func.to_string());
        }
        return Err(format!(
            "selector '{func}' must be 0x + 8 hex digits (4 bytes) or a function name"
        ));
    }
    if func.is_empty() || !func.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return Err(format!("invalid function name '{func}'"));
    }
    Ok(func.to_string())
}

/// Parse a raw `--args` value into display pieces (validated lazily by the
/// tokenizer when the driver compiles). Empty string = no arguments.
pub fn split_args(args_text: &str) -> Vec<String> {
    if args_text.trim().is_empty() {
        return Vec::new();
    }
    args_text.split(',').map(|s| s.trim().to_string()).collect()
}
