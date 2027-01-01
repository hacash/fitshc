//! debug / release flavor selection at the token layer.
//!
//! PLAN T7: debug code stays in the source and is visible in tests, the
//! official artifact drops it entirely. The mechanism is a token-stream pass
//! that runs right after tokenization, before any parsing:
//!
//! * `debug <statement>` / `debug { .. }` — kept (marker removed) in the debug
//!   artifact, dropped in the release artifact;
//! * `release <statement>` / `release { .. }` — the mirror image;
//! * `function debug <name>(..)` / `function release <name>(..)` — flavor halves; the
//!   artifact keeps its half with the marker token removed, the other half is
//!   dropped whole (indices re-derive from the plain parse, so stripping
//!   backfills every function index for free); a same-name pair must agree
//!   token by token (modifiers, parameters, return type).
//!
//! Debug output is plain `log(..)` written inside the debug forms; there is
//! no `print` shorthand (GP-T1: retired — `print` is not a keyword, any
//! occurrence fails as generic unknown syntax).
//!
//! A file with no markers passes through token-identically, so every legacy
//! compile is unchanged. Because the strip runs before
//! [`super::parse_top::parse_top_level`], the pre-scans (param shapes,
//! cross-contract call tables) see exactly the artifact's functions — a call
//! into a half the artifact does not carry fails with the normal
//! "function not found" errors.
//!
//! Top-level `debug <section-name> { }` test sections and `include` lines are T6
//! material and stay in the stream for both flavors (the parser records and
//! skips them; the artifact never depends on them).

use sys::Ret;

use super::state::span_pos_prefix;
use crate::Token::*;
use crate::rt::{KwTy, OpTy, Token, TokenSpan};

/// Which artifact a compile produces.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flavor {
    /// All debug code, no release-only code (pass 1 always runs this one).
    Debug,
    /// The official artifact: debug code stripped, release code kept.
    Release,
}

impl Flavor {
    fn keeps(&self, half: Flavor) -> bool {
        *self == half
    }
}

/// What the scan learned about the markers in one file.
#[derive(Debug, Default, Clone)]
pub struct FlavorInfo {
    /// Any debug/release statement, block or marked function was seen.
    pub markers_present: bool,
    /// `(contract, function)` of `function debug` halves without a release
    /// counterpart — callable only from the debug artifact. Call bodies
    /// referencing one become debug-only tests (skipped in the default run).
    pub debug_only_funcs: Vec<(String, String)>,
    /// `(contract, function)` of `function release` halves without a debug
    /// counterpart — absent from the debug artifact.
    pub release_only_funcs: Vec<(String, String)>,
}

/// One marked `function debug/release` declaration found by the scan.
struct MarkedFunc {
    contract: String,
    name: String,
    half: Flavor,
    /// Signature tokens after `function`, marker excluded — the pair-check
    /// basis ("signatures match token by token").
    sig: Vec<Token>,
    line: u32,
}

/// Strip `tokens`/`spans` down to the `flavor` artifact. `file` only labels
/// error positions.
pub fn strip_for_flavor(
    tokens: Vec<Token>,
    spans: Vec<TokenSpan>,
    flavor: Flavor,
    file: Option<&str>,
) -> Ret<(Vec<Token>, Vec<TokenSpan>, FlavorInfo)> {
    strip_for_flavor_files(tokens, spans, flavor, file, &[])
}

/// [`strip_for_flavor`] with the loader file table so errors name the file
/// `TokenSpan::file` points at.
pub fn strip_for_flavor_files(
    tokens: Vec<Token>,
    spans: Vec<TokenSpan>,
    flavor: Flavor,
    file: Option<&str>,
    files: &[String],
) -> Ret<(Vec<Token>, Vec<TokenSpan>, FlavorInfo)> {
    strip_stream(&tokens, &spans, flavor, file, files)
}

pub(super) fn strip_stream(
    tokens: &[Token],
    spans: &[TokenSpan],
    flavor: Flavor,
    file: Option<&str>,
    files: &[String],
) -> Ret<(Vec<Token>, Vec<TokenSpan>, FlavorInfo)> {
    let mut stripper = Stripper {
        toks: tokens,
        spans,
        out: Vec::new(),
        out_spans: Vec::new(),
        flavor,
        file: file.map(|f| f.to_string()),
        files: files.to_vec(),
        info: FlavorInfo::default(),
        marked: Vec::new(),
        contract: String::new(),
    };
    stripper.run()?;
    let info = std::mem::take(&mut stripper.info);
    let out = std::mem::take(&mut stripper.out);
    let out_spans = std::mem::take(&mut stripper.out_spans);
    Ok((out, out_spans, info))
}

struct Stripper<'a> {
    toks: &'a [Token],
    spans: &'a [TokenSpan],
    out: Vec<Token>,
    out_spans: Vec<TokenSpan>,
    flavor: Flavor,
    file: Option<String>,
    files: Vec<String>,
    info: FlavorInfo,
    marked: Vec<MarkedFunc>,
    /// Contract currently being scanned ("" outside any contract).
    contract: String,
}

/// Tokens that end a declaration when they appear where a body `{` was
/// expected: the next contract-body item, or the contract's closing brace.
/// Mirrors `collect::ends_bodyless_decl` (comma soft separators and the
/// retired `deploy` keyword included).
fn at_item_boundary(t: Option<&Token>) -> bool {
    match t {
        Some(Partition('{' | '}' | ',')) => true,
        Some(Keyword(
            KwTy::Function
            | KwTy::Abstract
            | KwTy::Const
            | KwTy::Library
            | KwTy::Inherit
            | KwTy::Deploy
            // `include` is a hard keyword; its statement ends the previous
            // declaration (the loader splices it away before the vm parse
            // on the fitshc path).
            | KwTy::Include,
        )) => true,
        Some(Keyword(KwTy::Define)) => true,
        _ => false,
    }
}

/// Calling context of [`Stripper::scan_expr_end`]. It
/// decides what a depth-0 post-operand `{` means:
///
/// * [`ExprCtx::IfWhileHead`] — the scan is an if/while CONDITION head, so a
///   depth-0 post-operand `{` is always the statement's block (`if x { ..
///   }` with a bare-identifier condition included) and ends the condition;
/// * [`ExprCtx::Statement`] — a plain statement, where a depth-0 `{` whose
///   preceding token is an identifier is the struct composite literal
///   (`var p = Point { x: 1 }`, `var q = ref Point { .. }` — plan D7/C:
///   `composite := head "{" items "}"` with `head ∈ { StructName | "ref"
///   StructName }`); any other depth-0 post-operand `{` still ends the
///   statement (the enclosing if/while block).
///
/// This is the plan's tie-break for the genuine lexical ambiguity `if x {`:
/// the two forms share the token shape `Identifier {`, so the distinction
/// rides the CALL SITE, not the tokens. Statement-level if/while never
/// reaches [`ExprCtx::Statement`] (the body dispatcher routes `if`/`while`
/// to [`Stripper::emit_if`] / [`Stripper::emit_while`] first), and an
/// if/while expression operand (`x = if c { 1 } else { 2 }`) scans through
/// [`Stripper::scan_if_extent`], which keeps the block reading.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExprCtx {
    Statement,
    IfWhileHead,
}

/// A type name in KEYWORD form — the operand tail after `is` / `as` in
/// [`Stripper::scan_expr_end`]. Mirrors the parser's accepted spellings
/// (`lang/syntax/expr.rs`: `is` takes `list`/`map`/`nil` or a scalar type
/// keyword, `as` takes a scalar type keyword). Identifier-shaped names are
/// already operands and need no special case.
fn is_type_name_token(t: Option<&Token>) -> bool {
    matches!(
        t,
        Some(Keyword(
            KwTy::U8
                | KwTy::U16
                | KwTy::U32
                | KwTy::U64
                | KwTy::U128
                | KwTy::Address
                | KwTy::Bytes
                | KwTy::Bool
                | KwTy::Tuple
                | KwTy::List
                | KwTy::Map
                | KwTy::Nil
        ))
    )
}

impl Stripper<'_> {
    fn n(&self) -> usize {
        self.toks.len()
    }

    fn tk(&self, i: usize) -> Option<&Token> {
        self.toks.get(i)
    }

    fn pos(&self, i: usize) -> String {
        match self.spans.get(i) {
            Some(s) if s.known() => span_pos_prefix(*s, &self.files, self.file.as_deref()),
            _ => String::new(),
        }
    }

    fn push(&mut self, i: usize) {
        self.out.push(self.toks[i].clone());
        self.out_spans
            .push(self.spans.get(i).copied().unwrap_or(TokenSpan::NONE));
    }

    fn run(&mut self) -> Ret<()> {
        let mut i = 0usize;
        let mut in_contract = false;
        while i < self.n() {
            if in_contract {
                if matches!(self.tk(i), Some(Partition('}'))) {
                    self.push(i);
                    i += 1;
                    in_contract = false;
                    self.contract.clear();
                    continue;
                }
                i = self.scan_contract_item(i)?;
                continue;
            }
            match self.tk(i) {
                Some(Keyword(KwTy::Contract | KwTy::Lockscript)) => {
                    self.push(i);
                    i += 1;
                    if let Some(name) = self
                        .tk(i)
                        .and_then(|t| t.ident_text().map(|x| x.to_string()))
                    {
                        self.contract = name;
                        self.push(i);
                        i += 1;
                    }
                    if matches!(self.tk(i), Some(Partition('{'))) {
                        self.push(i);
                        i += 1;
                        in_contract = true;
                    }
                }
                // body files hold one top-level `function`/`abstract`
                // definition; their markers are processed exactly like
                // in-contract ones (the contract name stays empty — the info
                // of a body file is discarded, the entry decl already
                // carries it).
                Some(Keyword(KwTy::Function)) => {
                    i = self.scan_function(i)?;
                }
                Some(Keyword(KwTy::Abstract)) => {
                    i = self.scan_abstract(i)?;
                }
                _ => {
                    self.push(i);
                    i += 1;
                }
            }
        }
        self.check_function_pairs()?;
        Ok(())
    }

    /// Verify every same-name marked pair agrees token by token and derive
    /// the debug-only / release-only function lists.
    fn check_function_pairs(&mut self) -> Ret<()> {
        let i = 0usize;
        while i < self.marked.len() {
            let name = self.marked[i].name.clone();
            let contract = self.marked[i].contract.clone();
            let half = self.marked[i].half;
            let mut j = i + 1;
            let mut pair: Option<usize> = None;
            while j < self.marked.len() {
                if self.marked[j].name == name
                    && self.marked[j].contract == contract
                    && self.marked[j].half != half
                {
                    pair = Some(j);
                    break;
                }
                j += 1;
            }
            match pair {
                Some(j) => {
                    if self.marked[i].sig != self.marked[j].sig {
                        let a = &self.marked[i];
                        let b = &self.marked[j];
                        return fail!(
                            "{}function pair '{}' of contract '{}' signatures differ token \
                             by token (the {} half at line {} vs the {} half at line {}); \
                             modifiers, parameters and the return type must match exactly",
                            self.pos_of_line(b.line),
                            name,
                            contract,
                            flavor_name(half),
                            a.line,
                            flavor_name(b.half),
                            b.line
                        );
                    }
                    // Remove the whole name group (further duplicate halves
                    // surface as duplicate-signature errors in the parse).
                    let mut k = i;
                    while k < self.marked.len() {
                        if self.marked[k].name == name && self.marked[k].contract == contract {
                            self.marked.remove(k);
                        } else {
                            k += 1;
                        }
                    }
                }
                None => {
                    let rec = &self.marked[i];
                    let is_debug = rec.half == Flavor::Debug;
                    let entry = (rec.contract.clone(), rec.name.clone());
                    if is_debug {
                        self.info.debug_only_funcs.push(entry);
                    } else {
                        self.info.release_only_funcs.push(entry);
                    }
                    self.marked.remove(i);
                }
            }
        }
        Ok(())
    }

    fn pos_of_line(&self, line: u32) -> String {
        match &self.file {
            Some(f) if line != 0 => format!("{f}:{line}: "),
            Some(f) => format!("{f}: "),
            None if line != 0 => format!("{line}: "),
            None => String::new(),
        }
    }

    /// One contract-body item (or a stray token of one). Returns the next
    /// index. Items without braces (const, library, inherit, rv64im
    /// `= 0x..` payloads) simply copy through.
    fn scan_contract_item(&mut self, i: usize) -> Ret<usize> {
        match self.tk(i) {
            Some(Keyword(KwTy::Function)) => self.scan_function(i),
            Some(Keyword(KwTy::Abstract)) => self.scan_abstract(i),
            Some(Keyword(KwTy::Define)) => self.scan_define(i),
            _ => {
                self.push(i);
                Ok(i + 1)
            }
        }
    }

    /// `define name($params) { body }` — macro bodies pass through opaquely
    /// (markers are function-body syntax, not macro syntax).
    ///
    /// the body is one balanced `{ .. }` group — brace-depth
    /// tracking keeps composite literals (`bind $o = {1:2}`) from closing
    /// the scan early.  The old first-`}` law ended the macro mid-body, so
    /// the macro's own closing brace fell to the contract walker, which
    /// closed the contract there and cleared the contract attribution of
    /// every later item (a `function debug` after the define recorded as
    /// contract `""`).  The body expands unprocessed in BOTH artifacts (no
    /// marker rewrite runs here) — macro bodies carry no debug-only syntax.
    fn scan_define(&mut self, mut i: usize) -> Ret<usize> {
        self.push(i); // define
        i += 1;
        // signature (`name ( $params )`) up to the body `{`
        while !matches!(self.tk(i), Some(Partition('{'))) {
            if i >= self.n() {
                return fail!("{}macro definition has no '{{' body", self.pos(i));
            }
            self.push(i);
            i += 1;
        }
        self.push(i); // body '{'
        i += 1;
        let mut depth = 1usize;
        while i < self.n() {
            match self.tk(i) {
                Some(Partition('{')) => {
                    depth += 1;
                    self.push(i);
                    i += 1;
                }
                Some(Partition('}')) => {
                    depth -= 1;
                    self.push(i);
                    i += 1;
                    if depth == 0 {
                        return Ok(i);
                    }
                }
                _ => {
                    self.push(i);
                    i += 1;
                }
            }
        }
        fail!(
            "{}bracket mismatch: macro body not closed (missing '}}')",
            self.pos(i)
        )
    }

    /// `abstract [modifier] Name(args) [-> ret] { body }` — markers are
    /// processed inside the hook body (PLAN: "inside function bodies, abstract hooks included").
    /// A signature without a `{` body (external body) ends at the next
    /// item boundary.
    ///
    /// The parameter list is skipped as one balanced `(...)` group (HVM:
    /// commas inside it are argument separators, not item boundaries — a
    /// multi-argument hook must not end the scan mid-signature, which used
    /// to clear the contract attribution for every marked function after
    /// the hook and left the hook body's markers unprocessed). Nested
    /// parens and a parenthesized return type are covered by the same
    /// balance walk.
    fn scan_abstract(&mut self, mut i: usize) -> Ret<usize> {
        self.push(i); // abstract
        i += 1;
        while i < self.n() {
            match self.tk(i) {
                Some(Partition('(')) => {
                    // Copy the whole balanced group: signature output stays
                    // token-identical in both artifacts.
                    let (next, copied) = self.copy_balanced(i, '(')?;
                    for &k in &copied {
                        self.push(k);
                    }
                    i = next;
                }
                Some(Operator(OpTy::LT)) => {
                    let next = self.skip_angle_group(i);
                    for k in i..next {
                        self.push(k);
                    }
                    i = next;
                }
                Some(Partition('{')) => {
                    return self.scan_funcbody(i);
                }
                t if at_item_boundary(t) => {
                    return Ok(i);
                }
                _ => {
                    self.push(i);
                    i += 1;
                }
            }
        }
        Ok(i)
    }

    /// `function [external] [debug|release] [modifier] Name(args) [-> ret]
    /// { body }` (a bodyless declaration or an rv64im `= payload` cannot
    /// carry a marker).
    fn scan_function(&mut self, mut i: usize) -> Ret<usize> {
        let fn_idx = i;
        let fn_line = self.spans.get(i).map(|s| s.line).unwrap_or(0);
        i += 1; // `function`
        let mut sig_idx: Vec<usize> = Vec::new();
        let mut half: Option<Flavor> = None;
        // modifiers and the optional marker, in either order
        loop {
            match self.tk(i).cloned() {
                // §7.3: the flavor markers are hard keywords now. Modifier /
                // marker positions never accept a RawIdentifier.
                Some(Keyword(kw @ (KwTy::Debug | KwTy::Release))) if self.is_func_marker(i) => {
                    half = Some(if kw == KwTy::Debug {
                        Flavor::Debug
                    } else {
                        Flavor::Release
                    });
                    self.info.markers_present = true;
                    i += 1; // the marker token never reaches the output
                }
                Some(Keyword(KwTy::External | KwTy::IrCode | KwTy::ByteCode)) => {
                    sig_idx.push(i);
                    i += 1;
                }
                // `function inline name(..)` — the modifier passes
                // through to the output (part of the declaration);
                // recognizing it here keeps the marked-function name
                // extraction (pairing below) on the real function name.
                // Only a modifier when a name follows (`function inline(..)`
                // is a function named `inline`, spelled `` `inline` `` since
                // §7.3 — a bare keyword cannot be the name).
                Some(Keyword(KwTy::Inline))
                    if matches!(
                        self.tk(i + 1),
                        Some(t)
                            if t.ident_text().is_some()
                                || matches!(t, Keyword(KwTy::Debug | KwTy::Release))
                    ) =>
                {
                    sig_idx.push(i);
                    i += 1;
                }
                _ => break,
            }
        }
        // name, argument list, optional return type — up to the body
        while i < self.n() {
            match self.tk(i) {
                Some(Partition('(')) => {
                    let (next, copied) = self.copy_balanced(i, '(')?;
                    sig_idx.extend(copied);
                    i = next;
                }
                Some(Operator(OpTy::LT)) => {
                    // keep commas inside `-> map<K, V>` inside the
                    // return type tail instead of tripping `at_item_boundary`.
                    let next = self.skip_angle_group(i);
                    for k in i..next {
                        sig_idx.push(k);
                    }
                    i = next;
                }
                Some(Partition('{')) => break,
                Some(Keyword(KwTy::Assign)) => break,
                t if at_item_boundary(t) => break,
                Some(_) => {
                    sig_idx.push(i);
                    i += 1;
                }
                None => break,
            }
        }
        let name = sig_idx
            .iter()
            .find_map(|&k| {
                // the `inline` modifier is a Keyword now, so
                // every identifier-position token in the signature IS the
                // name — plain or raw (escaped) alike. Keeps the
                // marked-function pairing (and the debug-only /
                // release-only tables) on the real function name.
                self.toks[k].ident_text().map(|t| t.to_string())
            })
            .unwrap_or_default();
        if let Some(h) = half {
            self.marked.push(MarkedFunc {
                contract: self.contract.clone(),
                name: name.clone(),
                half: h,
                sig: sig_idx.iter().map(|&k| self.toks[k].clone()).collect(),
                line: fn_line,
            });
        }
        match self.tk(i) {
            Some(Partition('{')) => {
                let keep = half.map(|h| self.flavor.keeps(h)).unwrap_or(true);
                if !keep {
                    let (next, _) = self.skip_balanced(i, '{');
                    return Ok(next);
                }
                self.push(fn_idx);
                for &k in &sig_idx {
                    self.push(k);
                }
                self.scan_funcbody(i)
            }
            Some(Keyword(KwTy::Assign)) => {
                if half.is_some() {
                    return fail!(
                        "{}a debug/release marked function requires an inline '{{ .. }}' body",
                        self.pos(i)
                    );
                }
                // rv64im `= <payload>`: `=` plus one literal/const token
                self.push(fn_idx);
                for &k in &sig_idx {
                    self.push(k);
                }
                self.push(i);
                i += 1;
                if i < self.n() {
                    self.push(i);
                    i += 1;
                }
                Ok(i)
            }
            _ => {
                // bodyless declaration (external body file): the marker is
                // stripped here and the body file is stripped with the same
                // flavor at parse time, so a marked pair may also live in
                // `.fi` files. A dropped half leaves nothing behind.
                if half == Some(Flavor::Release) && self.flavor == Flavor::Debug {
                    return Ok(i);
                }
                if half == Some(Flavor::Debug) && self.flavor == Flavor::Release {
                    return Ok(i);
                }
                self.push(fn_idx);
                for &k in &sig_idx {
                    self.push(k);
                }
                Ok(i)
            }
        }
    }

    /// A `{ .. }` group of body statements: the `{` pushed, the inner
    /// statements recursed through [`Self::scan_body_statement`], the `}`
    /// pushed; returns the index after `}`. Shared verbatim by the
    /// function-body face ([`Self::scan_funcbody`]) and the plain nested
    /// block face ([`Self::emit_block_contents`]) — only the unclosed-brace
    /// diagnostic differs (both texts are pinned), so the caller passes it.
    fn emit_braced_statements(&mut self, i: usize, unclosed: &str) -> Ret<usize> {
        self.push(i); // '{'
        let mut j = i + 1;
        while j < self.n() {
            match self.tk(j) {
                Some(Partition('}')) => {
                    self.push(j);
                    return Ok(j + 1);
                }
                Some(Partition(',')) => {
                    self.push(j);
                    j += 1;
                }
                _ => j = self.scan_body_statement(j, true)?,
            }
        }
        fail!("{}{}", self.pos(j), unclosed)
    }

    /// The zero-extent belt (pinned by
    /// `zero_extent_statement_is_a_directed_error_not_a_hang`): a boundary
    /// partition at statement position — the stranded-`)` shape any extent
    /// desync would produce — must fail the strip with a directed error
    /// instead of spinning the body loop forever.
    fn zero_extent_error(&self, i: usize) -> sys::Error {
        sys::Error::fault(format!(
            "{}statement scan did not advance (extent desync at statement position)",
            self.pos(i)
        ))
    }

    /// `function debug Name` / `function debug external Name`: the marker is
    /// followed by the name or a modifier. A function actually *named*
    /// debug/release is followed by `(`; `rv64im` kernels never take markers
    /// (their bodies are not FitSH statement code).
    fn is_func_marker(&self, i: usize) -> bool {
        match self.tk(i + 1) {
            // A modifier continues the declaration (`function debug external
            // name(..)`); the `rv64im` designator means `debug`/`release` is
            // the function NAME position (which only a raw identifier can
            // spell since §7.3 — a bare keyword name reaches the K8 error in
            // the parse, never the flavor scan).
            Some(Keyword(KwTy::External | KwTy::IrCode | KwTy::ByteCode | KwTy::Inline)) => true,
            Some(Keyword(KwTy::Rv64im)) => false,
            Some(Identifier(_)) | Some(RawIdentifier(_)) => true,
            _ => false,
        }
    }

    /// A `{ .. }` function/abstract body with statement-level marker
    /// processing. Returns the index after the closing `}`.
    fn scan_funcbody(&mut self, i: usize) -> Ret<usize> {
        // Same user-facing diagnostic as the parse phase (parse_func's body
        // scan) — the flavor scan is a second walker over the same braces
        // and must not report the same EOF under a different label.
        self.emit_braced_statements(
            i,
            "bracket mismatch: function body not closed (missing '}')",
        )
    }

    /// One statement inside a function body. `emit == false` only measures
    /// the extent (dropped code still walks the same extents).
    fn scan_body_statement(&mut self, i: usize, emit: bool) -> Ret<usize> {
        if let Some(Keyword(kw @ (KwTy::Debug | KwTy::Release))) = self.tk(i).cloned()
            && self.is_body_marker(i)
        {
            self.info.markers_present = true;
            let half = if kw == KwTy::Debug {
                Flavor::Debug
            } else {
                Flavor::Release
            };
            let keep = self.flavor.keeps(half);
            let j = i + 1;
            if matches!(self.tk(j), Some(Partition('{'))) {
                // block form
                if keep && emit {
                    let mut j = j + 1; // drop the braces, splice the contents
                    loop {
                        match self.tk(j) {
                            Some(Partition('}')) => {
                                j += 1;
                                break;
                            }
                            Some(Partition(',')) => {
                                j += 1; // drop separators left by the splice
                            }
                            _ => j = self.scan_body_statement(j, true)?,
                        }
                    }
                    return Ok(j);
                }
                let (next, _) = self.skip_balanced(j, '{');
                return Ok(next);
            }
            // statement form
            if keep && emit {
                return self.scan_body_statement(j, true);
            }
            return self.scan_body_statement(j, false);
        }
        if !emit {
            let end = self.scan_statement_end(i)?;
            if end == i {
                return Err(self.zero_extent_error(i));
            }
            return Ok(end);
        }
        // if / while statements need structural recursion (nested markers)
        match self.tk(i) {
            Some(Keyword(KwTy::If)) => self.emit_if(i),
            Some(Keyword(KwTy::While)) => self.emit_while(i),
            Some(Partition('{')) => self.emit_block_contents(i),
            _ => {
                let end = self.scan_statement_end(i)?;
                if end == i {
                    return Err(self.zero_extent_error(i));
                }
                for k in i..end {
                    self.push(k);
                }
                Ok(end)
            }
        }
    }

    /// `debug`/`release` at statement position is a marker unless clearly a
    /// variable use: an assignment / selector / call / index / operator
    /// continuation (back-compat for locals named `debug`).
    fn is_body_marker(&self, i: usize) -> bool {
        !matches!(
            self.tk(i + 1),
            Some(Keyword(
                KwTy::Assign
                    | KwTy::AsgAdd
                    | KwTy::AsgSub
                    | KwTy::AsgMul
                    | KwTy::AsgDiv
                    | KwTy::Dot
                    | KwTy::Colon
                    | KwTy::DColon
                    | KwTy::Is
                    | KwTy::As
                    | KwTy::And
                    | KwTy::Or
            )) | Some(Token::Operator(_))
                | Some(Partition('('))
                | Some(Partition('['))
                | Some(Partition('?'))
        )
    }

    /// Emit the condition tokens of an if/while head (`i` at the first
    /// condition token); returns the index of the block's `{`. Shared by
    /// [`Self::emit_if`] and [`Self::emit_while`].
    fn emit_condition(&mut self, i: usize) -> Ret<usize> {
        let cond_end = self.scan_expr_end(i, ExprCtx::IfWhileHead)?;
        for k in i..cond_end {
            self.push(k);
        }
        Ok(cond_end)
    }

    fn emit_if(&mut self, mut i: usize) -> Ret<usize> {
        self.push(i); // if
        i += 1;
        i = self.emit_condition(i)?;
        if !matches!(self.tk(i), Some(Partition('{'))) {
            return fail!("{}if statement missing '{{' block", self.pos(i));
        }
        i = self.emit_block_contents(i)?;
        while matches!(self.tk(i), Some(Keyword(KwTy::Else))) {
            self.push(i);
            i += 1;
            if matches!(self.tk(i), Some(Keyword(KwTy::If))) {
                // `else if` chain: the nested if consumes any further else
                return self.emit_if(i);
            }
            if !matches!(self.tk(i), Some(Partition('{'))) {
                return fail!("{}else branch missing '{{' block", self.pos(i));
            }
            i = self.emit_block_contents(i)?;
        }
        Ok(i)
    }

    fn emit_while(&mut self, mut i: usize) -> Ret<usize> {
        self.push(i); // while
        i += 1;
        i = self.emit_condition(i)?;
        if !matches!(self.tk(i), Some(Partition('{'))) {
            return fail!("{}while statement missing '{{' block", self.pos(i));
        }
        self.emit_block_contents(i)
    }

    /// Emit `{` .. `}` recursing into the inner statements. Returns the index
    /// after `}`.
    fn emit_block_contents(&mut self, i: usize) -> Ret<usize> {
        self.emit_braced_statements(i, "block not closed (missing '}')")
    }

    /// Extent (exclusive end) of one statement starting at `i`, no emission.
    fn scan_statement_end(&self, i: usize) -> Ret<usize> {
        match self.tk(i) {
            Some(Keyword(KwTy::If)) | Some(Keyword(KwTy::While)) => self.scan_if_extent(i),
            Some(Keyword(KwTy::Require)) => {
                // `require err, cond`: the comma belongs to the statement.
                let a = self.scan_expr_end(i + 1, ExprCtx::Statement)?;
                if matches!(self.tk(a), Some(Partition(','))) {
                    self.scan_expr_end(a + 1, ExprCtx::Statement)
                } else {
                    Ok(a)
                }
            }
            _ => self.scan_expr_end(i, ExprCtx::Statement),
        }
    }

    /// if / while extent: condition, then-block, else chain.
    fn scan_if_extent(&self, mut i: usize) -> Ret<usize> {
        i += 1; // if / while
        i = self.scan_expr_end(i, ExprCtx::IfWhileHead)?;
        if matches!(self.tk(i), Some(Partition('{'))) {
            let (next, _) = self.skip_balanced(i, '{');
            i = next;
        }
        while matches!(self.tk(i), Some(Keyword(KwTy::Else))) {
            i += 1;
            if matches!(self.tk(i), Some(Keyword(KwTy::If))) {
                return self.scan_if_extent(i);
            }
            if matches!(self.tk(i), Some(Partition('{'))) {
                let (next, _) = self.skip_balanced(i, '{');
                i = next;
            }
        }
        Ok(i)
    }

    /// Expression extent from `i` (exclusive end). A brace opened while an
    /// operand is expected is a literal/group container; a brace after a
    /// complete operand at depth 0 belongs to an enclosing if/while and ends
    /// the expression, as do `,` and `}` at depth 0 — EXCEPT in the
    /// [`ExprCtx::Statement`] context when the preceding token is an
    /// identifier (plain or raw): that is the depth-0 struct composite
    /// literal `Point { .. }` / `ref Point { .. }`. Inside
    /// `(..)` / `[..]` a brace after an operand is always a literal
    /// (`f(Point { x: 1 })`), never an enclosing block — the depth-0 rule
    /// alone would stop the extent at the literal's `{` and leave its `)`
    /// stranded, spinning the statement scanner.
    fn scan_expr_end(&self, mut i: usize, ctx: ExprCtx) -> Ret<usize> {
        let mut depth = 0usize;
        let mut expect_operand = true;
        while i < self.n() {
            match self.tk(i) {
                Some(Partition('(')) | Some(Partition('[')) => {
                    depth += 1;
                    expect_operand = true;
                }
                Some(Partition(')')) | Some(Partition(']')) => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    expect_operand = false;
                }
                Some(Partition('{')) => {
                    // A `{` while an operand is expected nests like `(` / `[`
                    // (map/list/tuple literal heads). Inside brackets a
                    // post-operand `{` is a composite literal too
                    // (`f(Point { .. })`). At depth 0 a post-operand `{` is an
                    // if/while block and ends the expression — unless the
                    // statement context sees an identifier right in front of
                    // it: `var p = Point { x: 1 }`, `var q = ref Point { .. }`
                    // (the `ref`-prefixed head is covered because the token
                    // before the brace is the struct NAME token). The
                    // if/while-head context keeps the block reading for the
                    // ambiguous bare-identifier condition (`if x {`).
                    if expect_operand || depth > 0 {
                        depth += 1;
                        expect_operand = true;
                    } else if ctx == ExprCtx::Statement
                        && matches!(
                            self.tk(i.wrapping_sub(1)),
                            Some(Identifier(_)) | Some(RawIdentifier(_))
                        )
                    {
                        depth += 1;
                        expect_operand = true;
                    } else {
                        break;
                    }
                }
                Some(Partition('}')) => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    expect_operand = false;
                }
                // A nested value block can contain multiple complete
                // statements, e.g. ir_leave(2, { x += 1 x }). Only its
                // delimiters affect the outer statement's extent. Applying
                // the top-level operand rules here would strand its ')'.
                _ if depth > 0 => {}
                Some(Partition(',')) => break,
                Some(Partition('?')) | Some(Token::Operator(_)) => {
                    expect_operand = true;
                }
                // WA defect 1 + plan R4: `is` / `as` take a TYPE NAME
                // (`is [not] <type>` in the parser, `as <scalar type>` for
                // casts, both extended by M2 with the reference-form struct
                // types). The name is the operand's tail, so consume it here
                // and mark the operand complete: the `{` of `if a is u8 {`
                // then starts the block instead of being read as a map
                // literal. `ref <Name>` is a TWO-token tail (`l as ref
                // Point`, plan D7) — consuming only `ref` used to leave the
                // name stranded, ending the extent mid-conversion and
                // desynchronizing the statement scan.
                Some(Keyword(KwTy::Is)) => {
                    i = self.scan_is_tail(i);
                    expect_operand = false;
                    continue;
                }
                Some(Keyword(KwTy::As)) => {
                    i = self.scan_as_tail(i);
                    expect_operand = false;
                    continue;
                }
                // `list<T>` / `map<K, V>` / `tuple<...>` inside
                // annotations (`debug var m: map<u64, u64> = ..`) must not let
                // their inner `,` terminate the statement at depth 0. Scoped
                // strictly to these three keywords followed by `<` so ordinary
                // `<` comparisons (`if a < b`, `require 1, a < b`) never enter.
                Some(Keyword(KwTy::List | KwTy::Map | KwTy::Tuple))
                    if matches!(self.tk(i + 1), Some(Operator(OpTy::LT))) =>
                {
                    i = self.skip_angle_group(i + 1);
                    expect_operand = false;
                    continue;
                }
                Some(Keyword(
                    KwTy::Assign
                    | KwTy::AsgAdd
                    | KwTy::AsgSub
                    | KwTy::AsgMul
                    | KwTy::AsgDiv
                    | KwTy::Dot
                    | KwTy::Colon
                    | KwTy::DColon
                    | KwTy::Arrow
                    | KwTy::Not
                    | KwTy::And
                    | KwTy::Or,
                )) => {
                    expect_operand = true;
                }
                Some(Keyword(KwTy::If)) | Some(Keyword(KwTy::While)) if expect_operand => {
                    i = self.scan_if_extent(i)?;
                    expect_operand = false;
                    continue;
                }
                Some(Keyword(
                    KwTy::Abort | KwTy::Revert | KwTy::End | KwTy::Break | KwTy::Continue,
                )) if expect_operand => {
                    i += 1;
                    break;
                }
                // `include` is a hard keyword (plan §preprocess). A function-body
                // `include "path"` is never spliced (depth ≥ 2) — the compile
                // fails later as keyword misuse; here it only needs a correct
                // statement extent: the keyword plus its path string, then the
                // statement ends, so flavor statements after it keep exact
                // bounds in both artifacts.
                Some(Keyword(KwTy::Include)) if expect_operand => {
                    i += 1;
                    if matches!(self.tk(i), Some(Bytes(_))) {
                        i += 1;
                    }
                    break;
                }
                // Complete value keywords (`nil`, `true`, `false`, `self`,
                // `this`, `upper`, `super` are operands in their own right —
                // the parser accepts them where a value is expected; `upper`
                // joins with the keyword registry so an `upper` operand
                // cannot break the extent).
                Some(Keyword(
                    KwTy::Nil
                    | KwTy::True
                    | KwTy::False
                    | KwTy::Self_
                    | KwTy::This
                    | KwTy::Upper
                    | KwTy::Super,
                )) => {
                    if expect_operand {
                        expect_operand = false;
                    } else {
                        break;
                    }
                }
                Some(Keyword(_)) if expect_operand => {
                    // operand-start keywords (log/var/return/require/throw/
                    // assert/..) keep waiting for the operand itself
                }
                Some(Keyword(_)) => break,
                Some(Identifier(_))
                | Some(RawIdentifier(_))
                | Some(Integer(_))
                | Some(IntegerWithSuffix(..))
                | Some(Character(_))
                | Some(Bytes(_))
                | Some(Address(_)) => {
                    if expect_operand {
                        expect_operand = false;
                    } else {
                        break;
                    }
                }
                // Any other partition (`;`, `:`, `<`, ...) cannot continue an
                // operand here; treat it as the statement boundary.
                Some(Partition(_)) => break,
                None => break,
            }
            i += 1;
        }
        Ok(i)
    }

    /// WA defect 1 + plan R4: the `is [not] [ref] <type>` operand tail. The
    /// type name is the operand's tail, so consuming it here marks the
    /// operand complete: the `{` of `if a is u8 {` then starts the block
    /// instead of being read as a map literal. `ref <Name>` is a TWO-token
    /// tail (`l as ref Point`, plan D7) — consuming only `ref` used to leave
    /// the name stranded, ending the extent mid-conversion and
    /// desynchronizing the statement scan. Exactly ONE type token follows
    /// the head (two for `ref Name`): `list` / `map` / `nil`, a scalar type
    /// keyword, or an identifier-shaped name (`ValueTy::from_name` —
    /// `lang/syntax/expr.rs`; struct names since M2). No `<...>` tail here:
    /// the parse's `is` arm never accepts a parameterized container
    /// (`is list<T>` is a directed error, D9), and a `<` after the
    /// type belongs to the expression level (comparison). The angle-group
    /// skip that used to sit below misfired on `is u64 < n` shapes exactly
    /// like the `as` one did.
    ///
    /// Returns the index after the consumed tail.
    fn scan_is_tail(&self, i: usize) -> usize {
        let mut i = i + 1; // `is`
        if matches!(self.tk(i), Some(Keyword(KwTy::Not))) {
            i += 1;
        }
        if matches!(self.tk(i), Some(Keyword(KwTy::Ref))) {
            i += 1;
        }
        if is_type_name_token(self.tk(i))
            || matches!(self.tk(i), Some(Identifier(_)) | Some(RawIdentifier(_)))
        {
            i += 1;
        }
        i
    }

    /// The `as <type>` cast operand tail: one type token (two for
    /// `ref Name`, plus a `<...>` container annotation tail for container
    /// heads) — a scalar type keyword, a container type, or an
    /// identifier-shaped name (the struct decode target, mirroring the `is`
    /// branch and the parser's struct-type positions). Leaving the name
    /// unconsumed would desynchronize the extent scan and strand the
    /// following `)`. §7.3.1: a raw identifier (escaped keyword-named
    /// struct) counts too. Returns the index after the consumed tail.
    fn scan_as_tail(&self, i: usize) -> usize {
        let mut i = i + 1; // `as`
        if matches!(self.tk(i), Some(Keyword(KwTy::Ref))) {
            i += 1;
        }
        if is_type_name_token(self.tk(i))
            || matches!(self.tk(i), Some(Identifier(_)) | Some(RawIdentifier(_)))
        {
            // Mirror the parse's cast arm (`lang/syntax/expr.rs`): only
            // `as list<..>` / `as map<..>` / `as tuple<..>` take a `<...>`
            // container-annotation tail. After a scalar or struct type a `<`
            // is an ordinary comparison operator (`assert x as u16 < 10000`,
            // the defi flashloan/cpmm construct bodies): reading it as an
            // annotation made skip_angle_group run ahead for a `>` that
            // never comes and strand the next statement's `)` as a
            // zero-extent statement, spinning the body loop forever.
            let head_container = matches!(
                self.tk(i),
                Some(Keyword(KwTy::List | KwTy::Map | KwTy::Tuple))
            );
            i += 1;
            if head_container && matches!(self.tk(i), Some(Operator(OpTy::LT))) {
                i = self.skip_angle_group(i);
            }
        }
        i
    }

    /// Skip a balanced `<...>` container type-argument group starting at
    /// `self.tk(i) == Operator(OpTy::LT)`. Handles `>>` (`OpTy::BSHR`) closing
    /// two nested levels and stops before `{` / `}` / `)` / EOF so malformed
    /// annotations never hang or swallow a body.
    fn skip_angle_group(&self, i: usize) -> usize {
        if !matches!(self.tk(i), Some(Operator(OpTy::LT))) {
            return i;
        }
        let mut depth = 1usize;
        let mut j = i + 1;
        while j < self.n() && depth > 0 {
            match self.tk(j) {
                Some(Operator(OpTy::LT)) => {
                    depth += 1;
                    j += 1;
                }
                Some(Operator(OpTy::GT)) => {
                    depth -= 1;
                    j += 1;
                }
                Some(Operator(OpTy::BSHR)) => {
                    depth = depth.saturating_sub(2);
                    j += 1;
                }
                Some(Partition('{' | '}' | ')')) => break,
                _ => j += 1,
            }
        }
        j
    }

    /// Copy a balanced bracket group starting at `i` (which must be `open`),
    /// returning (index after close, indices of the copied tokens, `i`'s
    /// opening included).
    fn copy_balanced(&mut self, i: usize, open: char) -> Ret<(usize, Vec<usize>)> {
        let close = match open {
            '(' => ')',
            '{' => '}',
            '[' => ']',
            _ => return fail!("internal: unsupported bracket"),
        };
        let mut depth = 0usize;
        let mut copied = Vec::new();
        let mut j = i;
        while j < self.n() {
            if let Some(Partition(c)) = self.tk(j) {
                if *c == open {
                    depth += 1;
                } else if *c == close {
                    depth -= 1;
                    copied.push(j);
                    if depth == 0 {
                        return Ok((j + 1, copied));
                    }
                    j += 1;
                    continue;
                }
            }
            copied.push(j);
            j += 1;
        }
        fail!("{}bracket not closed (missing '{}')", self.pos(i), close)
    }

    /// Skip a balanced bracket group starting at `i`, no emission.
    fn skip_balanced(&self, i: usize, open: char) -> (usize, Vec<Token>) {
        let close = match open {
            '(' => ')',
            '{' => '}',
            _ => ']',
        };
        let mut depth = 0usize;
        let mut j = i;
        while j < self.n() {
            if let Some(Partition(c)) = self.tk(j) {
                if *c == open {
                    depth += 1;
                } else if *c == close {
                    depth -= 1;
                    if depth == 0 {
                        return (j + 1, Vec::new());
                    }
                }
            }
            j += 1;
        }
        (self.n(), Vec::new())
    }
}

fn flavor_name(f: Flavor) -> &'static str {
    match f {
        Flavor::Debug => "debug",
        Flavor::Release => "release",
    }
}
