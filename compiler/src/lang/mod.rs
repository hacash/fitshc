//! FitSH parsing and compilation. Formatting and inspection live in fitsh-view.
pub use fitsh_view::lang::*;

#[cfg(feature = "syntax")]
use super::ir::*;
#[cfg(feature = "syntax")]
use super::rt::Token::*;
#[cfg(feature = "syntax")]
use super::rt::*;
#[cfg(feature = "syntax")]
use field::Address as FieldAddress;
#[cfg(feature = "syntax")]
use sys::*;

#[cfg(feature = "syntax")]
pub mod syntax;
/// re-export the tokenizer's span sidecar type for external
/// consumers (the `rt` module itself is `pub(crate)`).
pub use crate::rt::TokenSpan;
#[cfg(feature = "syntax")]
pub use syntax::{SpliceFn, Syntax};

#[cfg(feature = "syntax")]
include! {"const_literal.rs"}
#[cfg(feature = "syntax")]
include! {"const_expr.rs"}
#[cfg(feature = "syntax")]
include! {"tokenizer.rs"}

#[cfg(feature = "syntax")]
fn try_consume_display_lib_prelude(tokens: &[Token], start: usize) -> Option<usize> {
    let mut idx = start;
    if !matches!(tokens.get(idx), Some(Token::Keyword(KwTy::Lib))) {
        return None;
    }
    idx += 1;
    if !matches!(tokens.get(idx), Some(Token::Identifier(_))) {
        return None;
    }
    idx += 1;
    if !matches!(tokens.get(idx), Some(Token::Keyword(KwTy::Assign))) {
        return None;
    }
    idx += 1;
    if !matches!(tokens.get(idx), Some(Token::Integer(_))) {
        return None;
    }
    idx += 1;
    if matches!(
        tokens.get(idx),
        Some(Token::Keyword(KwTy::Colon)) | Some(Token::Partition(':'))
    ) {
        idx += 1;
        if !matches!(
            tokens.get(idx),
            Some(Token::Address(_)) | Some(Token::Identifier(_))
        ) {
            return None;
        }
        idx += 1;
    }
    Some(idx)
}

#[cfg(feature = "syntax")]
fn try_consume_display_const_prelude(tokens: &[Token], start: usize) -> Option<usize> {
    let mut idx = start;
    if !matches!(tokens.get(idx), Some(Token::Keyword(KwTy::Const))) {
        return None;
    }
    idx += 1;
    if !matches!(tokens.get(idx), Some(Token::Identifier(_))) {
        return None;
    }
    idx += 1;
    if !matches!(tokens.get(idx), Some(Token::Keyword(KwTy::Assign))) {
        return None;
    }
    idx += 1;
    if !matches!(
        tokens.get(idx),
        Some(Token::Integer(_)) | Some(Token::Bytes(_)) | Some(Token::Address(_))
    ) {
        return None;
    }
    Some(idx + 1)
}

#[cfg(feature = "syntax")]
fn skip_display_prelude(tokens: &[Token]) -> usize {
    let mut idx = 0usize;
    loop {
        if let Some(next) = try_consume_display_lib_prelude(tokens, idx) {
            idx = next;
            continue;
        }
        if let Some(next) = try_consume_display_const_prelude(tokens, idx) {
            idx = next;
            continue;
        }
        break;
    }
    idx
}

#[cfg(feature = "syntax")]
fn strip_display_root_block(tokens: &mut Vec<Token>) {
    let body_start = skip_display_prelude(tokens);
    if tokens.len() < body_start + 2 {
        return;
    }
    if !matches!(tokens.get(body_start), Some(Token::Partition('{'))) {
        return;
    }
    if !matches!(tokens.last(), Some(Token::Partition('}'))) {
        return;
    }
    let mut depth: isize = 0;
    let mut close_at: Option<usize> = None;
    for (i, tk) in tokens.iter().enumerate().skip(body_start) {
        match tk {
            Token::Partition('{') => depth += 1,
            Token::Partition('}') => {
                depth -= 1;
                if depth == 0 {
                    close_at = Some(i);
                    break;
                }
                if depth < 0 {
                    break;
                }
            }
            _ => {}
        }
    }
    if close_at != Some(tokens.len() - 1) {
        return;
    }
    let mut stripped = Vec::with_capacity(tokens.len() - 2);
    stripped.extend(tokens[..body_start].iter().cloned());
    stripped.extend(tokens[body_start + 1..tokens.len() - 1].iter().cloned());
    *tokens = stripped;
}

#[cfg(feature = "syntax")]
pub fn lang_to_irnode_with_sourcemap(
    langscript: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(IRNodeArray, SourceMap)> {
    parse_for(
        langscript,
        policy,
        vmwire::catalog::HostInterface::mainnet(),
    )
}

#[cfg(feature = "syntax")]
pub fn parse_for(
    langscript: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
) -> Ret<(IRNodeArray, SourceMap)> {
    let tkr = Tokenizer::new(langscript.as_bytes(), policy.clone());
    let mut tks = tkr.parse()?;
    // A file-level `{ ... }` wrapper (when `trim_root_block` is off) can appear after `lib`/`const`
    // prelude lines; skip those declarations before judging whether the braces are presentation-only.
    strip_display_root_block(&mut tks);
    let syx = Syntax::new(tks).with_hosts(hosts);
    syx.parse(policy)
}

#[cfg(feature = "syntax")]
pub fn lang_to_irnode(langscript: &str, policy: &chain_policy::ChainPolicy) -> Ret<IRNodeArray> {
    let (block, _) = lang_to_irnode_with_sourcemap(langscript, policy)?;
    Ok(block)
}

#[cfg(feature = "syntax")]
pub fn lang_to_ircode(langscript: &str, policy: &chain_policy::ChainPolicy) -> Ret<Vec<u8>> {
    let ir = lang_to_irnode(langscript, policy)?;
    Ok(crate::ir::encode_body(&ir)?)
}

#[cfg(feature = "syntax")]
pub fn lang_to_ircode_with_sourcemap(
    langscript: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Vec<u8>, SourceMap)> {
    let (ir, smap) = lang_to_irnode_with_sourcemap(langscript, policy)?;
    Ok((crate::ir::encode_body(&ir)?, smap))
}

/// Emit a source fragment. A complete main call uses `bytecode_for`.
#[cfg(feature = "syntax")]
pub fn lang_to_bytecode(langscript: &str, policy: &chain_policy::ChainPolicy) -> Ret<Vec<u8>> {
    let ir = lang_to_irnode(langscript, policy)?;
    Ok(hvm_codegen::codegen(&lower_body(&ir)?)?)
}

/// Compile a main call and check raw fragments against the same target.
#[cfg(feature = "syntax")]
pub fn bytecode_for(
    source: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
    expected: vmwire::catalog::HostVersion,
) -> Ret<Vec<u8>> {
    let (ir, _) = parse_for(source, policy, hosts.require(expected)?)?;
    let code = hvm_codegen::codegen_body(
        &lower_body(&ir)?,
        vmwire::rt::verify::VerifyEntryStack::Empty,
    )?;
    vmwire::rt::verify::verify_bytecodes(&code)?;
    hosts.check_bytecode(&code)?;
    Ok(code)
}
