//! top-level `debug <name> { .. }` test sections and `include` lines.
//!
//! `parse_top` records them as token ranges and skips their content, so the
//! compiled contract (the release artifact) is byte-identical to a source with
//! the sections removed. This module turns the records into source slices for
//! the test runner: the section body text is cut from the original file with
//! the tokenizer span table (1-based `line:col`, col counted in bytes), so
//! runner diagnostics keep real file positions.

use sys::Ret;

use super::state::ParseState;

/// One top-level debug section, ready for the CLI's DSL parser.
#[derive(Debug, Clone)]
pub struct DebugSection {
    pub name: String,
    /// Byte-exact body text: from the first token inside `{` up to (not
    /// including) the matching `}`. Empty when the body was taken from
    /// pretokenized spans that do not share one source buffer.
    pub body_text: String,
    /// Line of the `debug` keyword that opens the section (1-based, file).
    pub header_line: u32,
    /// File line of the first token inside the body (1-based). DSL-level
    /// positions inside `body_text` map to file lines through this offset.
    pub body_start_line: u32,
    /// Body tokens with original per-file spans. Non-empty after a compile
    /// that recorded the section; the test parsers prefer these over
    /// re-tokenizing `body_text`.
    pub body_tokens: Vec<crate::rt::Token>,
    pub body_spans: Vec<crate::rt::TokenSpan>,
    /// Loader file table (`TokenSpan::file` indexes both).
    pub files: Vec<String>,
    pub file_lines: Vec<Vec<String>>,
}

/// One top-level `include "path"` line.
#[derive(Debug, Clone)]
pub struct IncludeRef {
    pub path: String,
    pub line: u32,
}

/// Everything the test runner needs from one source file.
#[derive(Clone, Default)]
pub struct TopLevelTests {
    /// `None` for tests-only files (no `contract` block).
    pub contract_name: Option<String>,
    /// Every contract block in file order (T6: one file may carry several;
    /// `deploy <name>` without a path may target any of them by name).
    pub contracts: Vec<(String, crate::contract::Contract)>,
    pub sections: Vec<DebugSection>,
    pub includes: Vec<IncludeRef>,
    /// `library [<name>]` / `inherit [<name>]` entries that carried no address and
    /// no runner override: `(kind, name)`. The runner resolves each (deploy
    /// or `.code` load) and recompiles with real addresses.
    pub unresolved_addrs: Vec<(String, String)>,
    /// File-level consts (contract consts included): call bodies may
    /// reference them (PLAN.exp: `pack_asset(SERIAL, 5)`).
    pub consts: Vec<(String, Box<crate::FitIR>)>,
    /// Compiled `lockscript` blocks of this flavor (source order).
    pub lockscripts: Vec<super::lockscript::CompiledLockscript>,
    /// Source-order principals (`contract` / `lockscript`).
    pub units_order: Vec<super::state::Principal>,
    /// Per-contract source maps of this flavor.
    pub contract_source_maps: Vec<(String, Vec<(String, crate::rt::SourceMap)>)>,
}

/// Byte offset of the first byte of each line (line 1 → 0), for span →
/// offset conversion. `col` in spans counts bytes, so the table is exact.
fn line_start_offsets(source: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (i, b) in source.bytes().enumerate() {
        if b == b'\n' {
            starts.push(i + 1);
        }
    }
    starts
}

fn span_offset(line_starts: &[usize], line: u32, col: u32, max: usize) -> Option<usize> {
    if line == 0 || (line as usize) > line_starts.len() {
        return None;
    }
    let off = line_starts[line as usize - 1] + col.saturating_sub(1) as usize;
    (off <= max).then_some(off)
}

/// Cut the debug sections and includes out of `source` per the parse state.
/// Called after `parse_top_level` succeeded with the span sidecar present.
pub(super) fn extract_top_level_tests(
    source: &str,
    state: &ParseState,
    policy: &chain_policy::ChainPolicy,
) -> Ret<TopLevelTests> {
    let line_starts = line_start_offsets(source);
    let max = source.len();
    // Bounds spans must address `source` — the SPLICED text. `state.spans`
    // carry the original per-file lines the include loader kept for
    // diagnostics, so after a splice they no longer map through `source`'s
    // line starts: a net line delta inverted the derived bounds and masked
    // the section's real error behind `section body bounds inverted`. When a
    // fresh tokenization of `source` reproduces the parsed stream token for
    // token (always the case when the flavor strip is token-identical), its
    // spans ARE `source`-exact and carry the bounds; the original mapping
    // stays only for the marker-shifted streams.
    let local = (!state.debug_sections.is_empty())
        .then(|| {
            crate::lang::Tokenizer::new(source.as_bytes(), policy.clone())
                .parse_with_spans()
                .ok()
        })
        .flatten();
    let local_exact = local.as_ref().is_some_and(|(toks, _)| {
        toks.len() == state.tokens.len()
            && toks.iter().zip(state.tokens.iter()).all(|(a, b)| a == b)
    });
    let mut sections = Vec::with_capacity(state.debug_sections.len());
    for rec in &state.debug_sections {
        let start = state.spans.get(rec.body_start).copied();
        let end = state.spans.get(rec.body_end).copied();
        let (Some(start), Some(end)) = (start, end) else {
            return fail!(
                "debug section '{}': span table missing (built through the spanless path)",
                rec.name
            );
        };
        let (start_span, end_span) = if local_exact {
            let (_, lspans) = local
                .as_ref()
                .expect("local_exact implies a local tokenization");
            (
                lspans.get(rec.body_start).copied().unwrap_or(start),
                lspans.get(rec.body_end).copied().unwrap_or(end),
            )
        } else {
            (start, end)
        };
        let start_off = span_offset(&line_starts, start_span.line, start_span.col, max)
            .ok_or_else(|| format!("debug section '{}': start position out of range", rec.name))
            .map_err(sys::err)?;
        let end_off = span_offset(&line_starts, end_span.line, end_span.col, max)
            .ok_or_else(|| format!("debug section '{}': end position out of range", rec.name))
            .map_err(sys::err)?;
        // Only the marker-shifted fallback can still land here out of order
        // (the sidecar spans do not address this text). Degrade to the
        // documented empty-`body_text` mode instead of a bogus error:
        // `body_tokens` below still carry the section, so every test parser
        // keeps its input and the section's own directed error surfaces.
        let inverted = end_off < start_off;
        let body_text = if inverted {
            String::new()
        } else {
            // The body text must be valid UTF-8: it is a slice of the source file.
            source[start_off..end_off].to_string()
        };
        let body_tokens = state.tokens[rec.body_start..rec.body_end].to_vec();
        let body_spans = if state.spans.len() >= rec.body_end {
            state.spans[rec.body_start..rec.body_end].to_vec()
        } else {
            Vec::new()
        };
        sections.push(DebugSection {
            name: rec.name.clone(),
            body_text,
            header_line: rec.header_line,
            body_start_line: start.line,
            body_tokens,
            body_spans,
            files: state.files.clone(),
            file_lines: state.file_lines.clone(),
        });
    }
    let includes = state
        .includes
        .iter()
        .map(|rec| IncludeRef {
            path: rec.path.clone(),
            line: rec.line,
        })
        .collect();
    let unresolved_addrs = state.unresolved_addr_names.clone();
    let consts = state
        .consts
        .iter()
        .map(|(n, node)| (n.clone(), node.clone()))
        .collect();
    Ok(TopLevelTests {
        contract_name: (!state.contract_name.is_empty()).then(|| state.contract_name.clone()),
        contracts: state.all_contracts.clone(),
        sections,
        includes,
        unresolved_addrs,
        consts,
        lockscripts: state.all_lockscripts.clone(),
        units_order: state.units_order.clone(),
        contract_source_maps: state.all_source_maps.clone(),
    })
}
