//! `define` macro expansion over a body-level token stream (plan
//! §preprocess): `$param` substitution, local hygiene renaming against an
//! occupied-name set, recursive expansion of chained invocations, and the
//! total-expansion / recursion-depth caps.
//!
//! Dependency direction: consumed by [`super::compile_body`]
//! (`compile_body_with_macros` — the contract domain expands inside the
//! body compile) and by the fitshc test frontend (segment-level expansion,
//! `fitshc/src/testrt_front`); definitions are collected per block by
//! [`super::parse_top`] (`collect_block_macros`). No other fitshc module
//! may expand macros.

use super::state::MacroDef;
use crate::rt::Token::*;
use crate::rt::{KwTy, Token, TokenSpan};
use std::collections::HashSet;
use sys::Ret;

const MAX_EXPANSIONS: usize = 256;

/// expansion results may contain further macro calls — they
/// expand recursively, bounded by this depth cap. The in-place scanner
/// re-scans each replacement, so a chain (`a` expands to a `b` call, `b` to
/// a `c` call, …) shows up as consecutive expansions at-or-before the
/// previous expansion's start; more than [`MAX_EXPANSION_DEPTH`] of those is
/// a recursion and errors. Distinct macros may still chain freely below the
/// cap.
const MAX_EXPANSION_DEPTH: usize = 32;

/// expansion with the parallel span table. Expanded (substituted)
/// tokens inherit the invocation site's span; untouched tokens keep theirs.
///
/// public — the test domain expands at the SEGMENT level now
/// (the frontend expands every section function body once, before the role
/// scan, with the reserved-name set taken over the whole section); the
/// contract domain keeps expanding inside [`super::compile_body::
/// compile_body_with_macros`]. `reserved_names` are the names hygiene
/// renames must avoid ON TOP of the identifiers already present in `tokens`
/// and in the macro bodies.
pub fn expand_macros_with_spans(
    tokens: Vec<Token>,
    spans: &[TokenSpan],
    macros: &[MacroDef],
    reserved_names: &[String],
) -> Ret<(Vec<Token>, Vec<TokenSpan>)> {
    let mut tokens = tokens;
    let mut occupied = HashSet::new();
    occupied.extend(reserved_names.iter().cloned());
    // §7.3.1: a raw identifier occupies its NAME TEXT like a plain one.
    for token in tokens
        .iter()
        .chain(macros.iter().flat_map(|d| d.body.iter()))
    {
        if let Some(name) = token.ident_text() {
            occupied.insert(name.to_string());
        }
    }
    let mut spans = spans.to_vec();
    // Pad the sidecar when the input came through the spanless path.
    if spans.len() < tokens.len() {
        spans.resize(tokens.len(), TokenSpan::NONE);
    }
    let mut expansion_id = 0usize;
    let mut expansions = 0usize;
    let mut chain_depth = 0usize;
    let mut last_expansion_at: Option<usize> = None;
    let mut idx = 0usize;
    while idx < tokens.len() {
        if let Some((name, args, after)) = invocation(&tokens, idx)? {
            let at = spans.get(idx).copied().unwrap_or(TokenSpan::NONE);
            let pre = if at.known() {
                format!("{at}: ")
            } else {
                String::new()
            };
            let def = macros
                .iter()
                .find(|m| m.name == name)
                .ok_or_else(|| sys::Error::fault(format!("{pre}unknown macro '{name}'")))?;
            if args.len() != def.params.len() {
                return Err(sys::Error::fault(format!(
                    "{pre}macro '{name}' expects {} arguments, got {}",
                    def.params.len(),
                    args.len()
                )));
            }
            if args
                .iter()
                .any(|arg| !matches!(arg.as_slice(), [Identifier(_)] | [RawIdentifier(_)]))
            {
                return Err(sys::Error::fault(format!(
                    "{pre}macro '{name}' arguments must be variable names"
                )));
            }
            expansions += 1;
            if expansions > MAX_EXPANSIONS {
                return Err(sys::Error::fault(format!(
                    "{pre}macro expansion limit exceeded (possible recursion)"
                )));
            }
            // Recursive expansion depth: an expansion that re-introduces an
            // invocation at-or-before its own start continues the chain
            // (a self-recursive or mutually-recursive macro nest); one past
            // a moved-on scan head starts a new chain.
            chain_depth = match last_expansion_at {
                Some(prev) if idx <= prev => chain_depth + 1,
                _ => 1,
            };
            last_expansion_at = Some(idx);
            if chain_depth > MAX_EXPANSION_DEPTH {
                return Err(sys::Error::fault(format!(
                    "{pre}macro expansion depth limit exceeded ({MAX_EXPANSION_DEPTH}, \
                     recursive macro '{name}'?)"
                )));
            }
            let mut substitutions = Vec::with_capacity(args.len());
            for (param, arg) in def.params.iter().zip(args) {
                substitutions.push((param.as_str(), arg[0].clone()));
            }
            let mut replacement = def.body.clone();
            hygienize_locals(&mut replacement, expansion_id, &mut occupied);
            for token in &mut replacement {
                if let Identifier(name) = token
                    && let Some((_, value)) = substitutions.iter().find(|(param, _)| param == name)
                {
                    *token = value.clone();
                }
            }
            expansion_id += 1;
            let repl_spans = vec![at; replacement.len()];
            tokens.splice(idx..after, replacement);
            spans.splice(idx..after, repl_spans);
        } else {
            idx += 1;
        }
    }
    Ok((tokens, spans))
}

/// Parsed `macro` invocation: name, argv token groups, next index.
type MacroInvocation = (String, Vec<Vec<Token>>, usize);

fn invocation(tokens: &[Token], idx: usize) -> Ret<Option<MacroInvocation>> {
    // §7.3: `macro` is a hard keyword; the dispatch position never accepts a
    // RawIdentifier. The NAME after it is an identifier position —
    // plain or raw (``macro `release`(x)`` names the macro `release`).
    if !matches!(tokens.get(idx), Some(Keyword(KwTy::Macro))) {
        return Ok(None);
    }
    let Some(name) = tokens.get(idx + 1).and_then(|t| t.ident_text()) else {
        return Ok(None);
    };
    let name = name.to_string();
    if !matches!(tokens.get(idx + 2), Some(Partition('('))) {
        return Ok(None);
    }
    let mut args = Vec::new();
    let mut current = Vec::new();
    let mut stack = Vec::new();
    for (offset, token) in tokens.iter().enumerate().skip(idx + 3) {
        match token {
            Partition('(' | '[' | '{') => {
                stack.push(token.clone());
                current.push(token.clone());
            }
            Partition(')' | ']' | '}') => {
                if stack.is_empty() && matches!(token, Partition(')')) {
                    if !current.is_empty() || !args.is_empty() {
                        args.push(current);
                    }
                    return Ok(Some((name.clone(), args, offset + 1)));
                }
                match (stack.pop(), token) {
                    (Some(Partition('(')), Partition(')'))
                    | (Some(Partition('[')), Partition(']'))
                    | (Some(Partition('{')), Partition('}')) => current.push(token.clone()),
                    _ => return fail!("mismatched delimiter in macro invocation"),
                }
            }
            Partition(',') if stack.is_empty() => {
                args.push(std::mem::take(&mut current));
            }
            _ => current.push(token.clone()),
        }
    }
    fail!("unterminated macro invocation '{}'", name)
}

fn hygienize_locals(tokens: &mut [Token], expansion_id: usize, occupied: &mut HashSet<String>) {
    let mut private = Vec::<String>::new();
    for idx in 0..tokens.len().saturating_sub(1) {
        if matches!(
            tokens[idx],
            Keyword(
                crate::rt::KwTy::Var
                    | crate::rt::KwTy::Let
                    | crate::rt::KwTy::Const
                    | crate::rt::KwTy::Bind
            )
        ) && let Some(name) = tokens[idx + 1].ident_text()
            && !name.starts_with('$')
        {
            private.push(name.to_string());
        }
    }
    let mut renames = Vec::<(String, String)>::new();
    for name in private {
        if renames.iter().any(|(original, _)| original == &name) {
            continue;
        }
        let mut attempt = 0usize;
        let generated = loop {
            let suffix = if attempt == 0 {
                format!("__macro_{}", expansion_id)
            } else {
                format!("__macro_{}_{}", expansion_id, attempt)
            };
            let candidate = format!("{}{}", name, suffix);
            if occupied.insert(candidate.clone()) {
                break candidate;
            }
            attempt += 1;
        };
        renames.push((name, generated));
    }
    // the same keep-position law the splice renamer
    // uses — selectors/field names after `.`, constructor and struct
    // declaration field names, and type-position identifiers never rename;
    // everything else that binds or references a variable does (§7.3.1: a
    // raw reference renames to the fresh plain name).
    let keep = crate::lang::syntax::splice::hygienic_keep_positions(tokens);
    for (i, token) in tokens.iter_mut().enumerate() {
        if keep.contains(&i) {
            continue;
        }
        if let Some(name) = token.ident_text()
            && let Some((_, generated)) = renames.iter().find(|(original, _)| original == name)
        {
            *token = Identifier(generated.clone());
        }
    }
}
