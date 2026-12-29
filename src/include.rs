//! Compile-time `include "path"` loading — the SINGLE include entry point
//! . One reader for file-top splices, `contract`/`lockscript`
//! block bodies and `debug` section bodies. Each file keeps its own line
//! numbers; `TokenSpan::file` indexes `LoadedSource::files`. The vm stays
//! filesystem-free.
//!
//! `include` is a language hard keyword (`KwTy::Include`), written
//! `include "path"` — never a function call. Splice scopes (file top,
//! contract/lockscript block, debug section) are recognized by brace depth:
//! depth 0 is the file top, depth 1 is a block/section body; depth ≥ 2 is a
//! nested block (a function body, a macro body) — `include` there is NEVER
//! spliced and fails later as keyword misuse.
//!
//! # Include Interaction Law (Single Source of Truth)
//!
//! Paths are resolved relative to the including file and lexically normalized
//! (`.` / `..`). Existence is always checked first at every splice site — a
//! nonexistent path ALWAYS errors (`include file '…' not found`), even on a
//! repeated or otherwise deduped site. Thereafter, precedence is strict:
//!
//! 1. **Stack back-edge → error (checked FIRST).** If the normalized path is
//!    already on the CURRENT expansion stack, loading fails immediately with
//!    `include cycle: A -> B -> A` (rendering the active stack suffix through
//!    the closing repeat). This check runs BEFORE any per-scope dedup lookup,
//!    so a stack-resident path is never silently absorbed as a no-op.
//! 2. **Per-scope dedup (otherwise).** If not on the current stack, the same
//!    normalized path splices at most once per scope: the file top, each
//!    `contract`/`lockscript` block, or each `debug` segment. Transitive
//!    top-level includes inside an included file inherit the root include's
//!    scope. A repeat in the same scope is a no-op (the `include` statement is
//!    dropped, nothing splices, and `LoadedSource::includes` is unchanged).
//! 3. **Scope independence.** Distinct scopes keep independent dedup sets: the
//!    same fragment can be included separately by file top, multiple `debug`
//!    segments, and multiple `contract`/`lockscript` blocks, splicing once
//!    into each.
//!
//! ## Distinguished Shapes
//!
//! - **Diamond (no stack back-edge) → OK:**
//!   - Across scopes: `debug S1 { include "b" }` and `debug S2 { include "c" }`
//!     with `b -> d`, `c -> d`. `S1` and `S2` are independent (rule 3), so each
//!     splices its own `d`.
//!   - Within one scope: `debug S { include "b"; include "c" }` with `b -> d`,
//!     `c -> d`. `d` finishes and pops off the stack before `c` reaches it, so
//!     rule 1 passes and rule 2 merges `d` once.
//! - **Back-edge closing a cycle in one scope → `include cycle` error:**
//!   - `debug S { include "a" }` with `a -> b` and `b -> a` (or a diamond
//!     `a -> b -> d`, `a -> c -> d` where `d -> a`): when the closing edge
//!     reaches `a`, `a` is both in `S`'s scope set AND on the current stack;
//!     rule 1 fires first and errors with `include cycle: …/a -> …/b -> …/a`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::vm::lang::{TokenSpan, Tokenizer};
use crate::vm::{KwTy, Token};

/// One loaded compilation: tokens from every spliced file, each retaining its
/// original per-file line numbers.
///
/// Under the module's include interaction law:
/// - `includes` lists every actually-loaded normalized path ONCE in global
///   first-seen order (the entry is omitted; dedup no-ops add nothing).
/// - `files` / `file_lines` gain an entry per non-deduped splice (entry is
///   index 0); a fragment spliced into two independent scopes therefore gets
///   two `file_id`s, while a same-scope repeat adds none.
/// - `tokens` and `spans` stay 1:1, with each `TokenSpan::file` indexing
///   `files` and `file_lines`.
#[derive(Clone, Debug)]
pub struct LoadedSource {
    /// Display paths. Index 0 is the entry. `TokenSpan::file` indexes this.
    pub files: Vec<String>,
    /// Source lines of `files`, for diagnostics and assert-text lookup.
    pub file_lines: Vec<Vec<String>>,
    /// Included files in first-seen order (the entry is not in this list).
    /// A per-scope dedup no-op does not add an entry (nothing loaded).
    pub includes: Vec<PathBuf>,
    /// Spliced text. Inspect and string-based tools still read this.
    pub text: String,
    pub tokens: Vec<Token>,
    pub spans: Vec<TokenSpan>,
}

/// Load `entry`, splicing `include "path"` at file top (depth 0) and inside
/// `contract`/`lockscript` blocks and `debug` segments (depth 1).
///
/// Enforces the module's strict precedence law at every splice site:
/// 0. Resolve & lexically normalize path; nonexistent files always error.
/// 1. Stack back-edge check FIRST → `include cycle: A -> B -> A` error.
/// 2. Per-scope dedup otherwise (file top / per block / per segment;
///    transitive includes inherit the root include's scope; repeat = no-op).
/// 3. Scopes are independent (same fragment splices once per scope).
///
/// `include` at brace depth ≥ 2 (function or macro body) is never spliced and
/// fails later as keyword misuse. Included files drop a leading `pragma fitsh`.
pub fn load_source(
    entry: &Path,
    source: &str,
    policy: &chain_policy::ChainPolicy,
) -> Result<LoadedSource, String> {
    let mut stack = Vec::new();
    let mut files = Vec::new();
    let mut file_lines = Vec::new();
    let mut includes = Vec::new();
    // The entry compilation's file-top scope: every include spliced at top
    // level — in the entry or in any file reached from a top-level include —
    // dedups against this one set.
    let mut top_scope = BTreeSet::new();
    let piece = load_one(
        entry,
        source,
        &mut stack,
        &mut files,
        &mut file_lines,
        &mut includes,
        &mut top_scope,
        policy,
    )?;
    Ok(LoadedSource {
        files,
        file_lines,
        includes,
        text: piece.text,
        tokens: piece.tokens,
        spans: piece.spans,
    })
}

/// Text form of [`load_source`] for callers that only need the splice.
pub fn expand_includes(
    entry: &Path,
    source: &str,
    policy: &chain_policy::ChainPolicy,
) -> Result<(String, Vec<PathBuf>), String> {
    let loaded = load_source(entry, source, policy)?;
    Ok((loaded.text, loaded.includes))
}

struct Piece {
    text: String,
    tokens: Vec<Token>,
    spans: Vec<TokenSpan>,
}

/// The `include cycle: A -> B -> A` error for `stack` from the closing
/// repeat's position (`from` = index of the first occurrence; the repeated
/// path is already pushed). Both cycle sites render through here so the
/// message stays one law.
fn cycle_error(stack: &[PathBuf], from: usize) -> String {
    let cycle = stack[from..]
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(" -> ");
    format!("include cycle: {cycle}")
}

/// One splice site found during the scan. `block_open` is the token index of
/// the enclosing block's `{` when the site sits at depth 1 (a
/// contract/lockscript block or debug section) — each such block is its own
/// dedup scope; `None` marks a file-top site (the inherited scope).
struct Site {
    start_i: usize,
    end_i: usize,
    rel: String,
    block_open: Option<usize>,
}

#[allow(clippy::too_many_arguments)]
fn load_one(
    file: &Path,
    source: &str,
    stack: &mut Vec<PathBuf>,
    files: &mut Vec<String>,
    file_lines: &mut Vec<Vec<String>>,
    includes: &mut Vec<PathBuf>,
    scope: &mut BTreeSet<PathBuf>,
    policy: &chain_policy::ChainPolicy,
) -> Result<Piece, String> {
    let canon = lexical(file);
    if let Some(i) = stack.iter().position(|p| p == &canon) {
        stack.push(canon);
        return Err(cycle_error(stack, i));
    }
    stack.push(canon.clone());
    let file_id = u16::try_from(files.len())
        .map_err(|_| format!("{}: too many included files", file.display()))?;
    files.push(file.display().to_string());
    file_lines.push(source.lines().map(|l| l.to_string()).collect());

    let (tokens, mut spans) = Tokenizer::new(source.as_bytes(), policy.clone())
        .parse_with_spans()
        .map_err(|e| format!("{}:{e}", file.display()))?;
    for span in &mut spans {
        span.file = file_id;
    }
    // Dedup sets of THIS file's own block scopes, keyed by the opening
    // brace's token index. File-top sites reuse the inherited `scope`.
    let mut block_sets: Vec<(usize, BTreeSet<PathBuf>)> = Vec::new();
    let mut sites: Vec<Site> = Vec::new();
    let mut depth = 0i32;
    let mut block_open: Option<usize> = None;
    let mut i = 0usize;
    while i < tokens.len() {
        match &tokens[i] {
            Token::Partition('{') => {
                if depth == 0 {
                    block_open = Some(i);
                }
                depth += 1;
            }
            Token::Partition('}') => {
                depth -= 1;
                if depth == 0 {
                    block_open = None;
                }
            }
            // `include` is a hard keyword. Only depth < 2 (file top /
            // contract / lockscript / debug bodies) is a splice scope; at
            // depth ≥ 2 (a function body, a macro body) the statement is
            // left in the stream and the function compiler fails it as
            // keyword misuse.
            Token::Keyword(KwTy::Include) => {
                if depth < 2 {
                    let at = spans.get(i).copied().unwrap_or(TokenSpan::NONE);
                    let loc = format!("{}:{}:{}", file.display(), at.line, at.col);
                    let Some(Token::Bytes(b)) = tokens.get(i + 1) else {
                        stack.pop();
                        return Err(format!("{loc}: include expects a \"path\" string"));
                    };
                    let path = String::from_utf8(b.clone())
                        .map_err(|_| format!("{loc}: include path must be valid UTF-8"))?;
                    sites.push(Site {
                        start_i: i,
                        end_i: i + 1,
                        rel: path,
                        block_open,
                    });
                }
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }

    if sites.is_empty() {
        stack.pop();
        return Ok(Piece {
            text: source.to_string(),
            tokens,
            spans,
        });
    }

    let mut text = String::new();
    let mut out_tokens = Vec::new();
    let mut out_spans = Vec::new();
    let mut pos = 0usize;
    let mut tok_pos = 0usize;
    for site in sites {
        let Site {
            start_i,
            end_i,
            rel,
            block_open,
        } = site;
        // Keep the separator policy: splice up to the next token or, for
        // a final include, exactly through its closing quote.
        let start = spans[start_i].start as usize;
        let end = spans.get(end_i + 1).map_or(spans[end_i].end, |s| s.start) as usize;
        if start >= pos {
            text.push_str(&source[pos..start]);
        }
        out_tokens.extend(tokens[tok_pos..start_i].iter().cloned());
        out_spans.extend_from_slice(&spans[tok_pos..start_i]);
        let inc_path = resolve_include(file, &rel);
        if !inc_path.is_file() {
            stack.pop();
            let at = spans.get(start_i).copied().unwrap_or(TokenSpan::NONE);
            return Err(format!(
                "{}:{}:{}: include file '{rel}' not found",
                file.display(),
                at.line,
                at.col
            ));
        }
        // A back-edge on the CURRENT expansion stack is a cycle (plan
        // §preprocess). The check runs BEFORE the per-scope dedup: a stack-resident
        // path must error even when it is already in the scope set — the
        // dedup no-op used to absorb the closing edge of `A → B → A` inside
        // one scope, so the file compiled green instead of failing.
        if let Some(i) = stack.iter().position(|p| p == &inc_path) {
            stack.push(inc_path);
            return Err(cycle_error(stack, i));
        }
        // Per-scope dedup: pick the site's scope set — the inherited one for
        // a file-top site, the enclosing block's own set otherwise (created
        // on first use) — and make a repeat a no-op (drop the statement,
        // splice nothing). Siblings are never a cycle: they are not on the
        // stack any more once their own expansion finished, so a diamond
        // still merges exactly once below.
        let scope_set: &mut BTreeSet<PathBuf> = match block_open {
            None => scope,
            Some(open) => {
                let found = block_sets.iter().position(|(idx, _)| *idx == open);
                let at = match found {
                    Some(at) => at,
                    None => {
                        block_sets.push((open, BTreeSet::new()));
                        block_sets.len() - 1
                    }
                };
                &mut block_sets[at].1
            }
        };
        if !scope_set.insert(inc_path.clone()) {
            pos = end;
            tok_pos = end_i + 1;
            continue;
        }
        if !includes.iter().any(|p| p == &inc_path) {
            includes.push(inc_path.clone());
        }
        let inc_text = std::fs::read_to_string(&inc_path)
            .map_err(|e| format!("reading {}: {e}", inc_path.display()))?;
        let stripped = strip_pragma(&inc_text).to_string();
        // The recursion inherits this site's scope set: everything the child
        // splices at ITS top level belongs to the same scope.
        let expanded = load_one(
            &inc_path, &stripped, stack, files, file_lines, includes, scope_set, policy,
        )?;
        text.push_str(&expanded.text);
        if !text.ends_with('\n') {
            text.push('\n');
        }
        out_tokens.extend(expanded.tokens);
        out_spans.extend(expanded.spans);
        pos = end;
        tok_pos = end_i + 1;
    }
    text.push_str(&source[pos..]);
    out_tokens.extend(tokens[tok_pos..].iter().cloned());
    out_spans.extend_from_slice(&spans[tok_pos..]);
    stack.pop();
    Ok(Piece {
        text,
        tokens: out_tokens,
        spans: out_spans,
    })
}

fn strip_pragma(text: &str) -> &str {
    let t = text.trim_start();
    // Exact directive only (`pragma fitsh <version>`, parse_top.rs grammar):
    // the word after `pragma` must be `fitsh`. A bare `pragma` prefix used
    // to swallow unrelated first lines (`pragma_x = 7` vanished silently and
    // the definition below was reported as missing).
    let matches_directive = t
        .strip_prefix("pragma")
        .and_then(|rest| rest.split_whitespace().next())
        .is_some_and(|word| word == "fitsh");
    if !matches_directive {
        return text;
    }
    match t.find('\n') {
        Some(i) => t[i + 1..].trim_start_matches('\r'),
        None => "",
    }
}

fn resolve_include(from: &Path, rel: &str) -> PathBuf {
    let p = Path::new(rel);
    let joined = if p.is_absolute() {
        p.to_path_buf()
    } else {
        from.parent().unwrap_or_else(|| Path::new(".")).join(p)
    };
    lexical(&joined)
}

fn lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}
