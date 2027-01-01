//! FitSH and assembly output for protocol IR.
use super::ir::*;
use super::rt::*;
use std::convert::Infallible;
use sys::*;

pub mod compound;
pub use crate::rt::TokenSpan;
include!("print_option.rs");
include!("decompilation_helper.rs");
include!("ir_payload.rs");
include!("ir_literal.rs");
include!("formater.rs");

pub mod asm;
pub use asm::{
    AsmFormat, DecodedInst, assemble_bytecode, assemble_bytecode_as, assemble_ircode,
    assemble_ircode_as, decode_bytecode, disassemble_bytecode_asm, disassemble_bytecode_raw,
    disassemble_ircode_asm, disassemble_ircode_raw, format_bytecode, format_ircode,
};

/// Human-readable token description for error messages: never
/// leaks Rust enum variants or Debug output; identifiers/literals are quoted,
/// keywords mirror their source spelling.
pub fn token_desc(t: &Token) -> String {
    match t {
        Token::Keyword(k) => format!("'{}'", kw_desc(*k)),
        Token::Operator(o) => format!("'{}'", o.symbol()),
        Token::Partition(c) => format!("'{}'", c),
        Token::Identifier(s) => format!("'{}'", s),
        Token::RawIdentifier(s) => format!("'`{}`'", s),
        Token::Integer(n) => format!("'{}'", n),
        Token::IntegerWithSuffix(n, k) => format!("'{}{}'", n, kw_desc(*k)),
        Token::Character(c) => format!("'{}'", *c as char),
        Token::Bytes(b) => format!("'0x{}'", hex::encode(b)),
        Token::Address(a) => format!("'{}'", a.to_readable()),
    }
}

/// `token_desc` for an optional lookahead: a missing token renders as
/// `end of input` instead of `None`.
pub fn token_desc_opt(t: Option<&Token>) -> String {
    t.map(token_desc)
        .unwrap_or_else(|| "end of input".to_string())
}

/// Source spelling of a token without the quotes [`token_desc`] adds
/// (T2: rendering scanned declaration tokens for build-tool hints).
pub fn token_text(t: &Token) -> String {
    match t {
        Token::Keyword(k) => kw_desc(*k),
        Token::Operator(o) => o.symbol().to_string(),
        Token::Partition(c) => c.to_string(),
        Token::Identifier(s) => s.clone(),
        // The raw identifier renders back WITH its escape so rendered
        // declarations re-parse to the same token.
        Token::RawIdentifier(s) => format!("`{}`", s),
        Token::Integer(n) => n.to_string(),
        Token::IntegerWithSuffix(n, k) => format!("{}{}", n, kw_desc(*k)),
        Token::Character(c) => (*c as char).to_string(),
        Token::Bytes(b) => format!("0x{}", hex::encode(b)),
        Token::Address(a) => a.to_readable(),
    }
}

/// The NAME TEXT a selector position (after `.` / `:` / `::`) resolves to
/// (§9.13①): an identifier or raw identifier answers its text; a bare
/// keyword answers its source spelling (the `test.view` / `test.deploy` /
/// `test.log` hook pass-through). Static scans use this so their
/// registration matches the runtime selector bytes exactly.
pub fn selector_name_text(t: &Token) -> Option<String> {
    match t {
        Token::Keyword(k) => Some(kw_source_spelling(*k)),
        other => other.ident_text().map(|s| s.to_string()),
    }
}

/// The source-safe spelling of an identifier NAME: a name that
/// spells a reserved keyword is rendered as `` `name` `` so decompiled /
/// formatted output is legal source again; any other name passes
/// through unchanged. Used by the decompiler and `fitshc fmt`.
pub fn escape_ident_name(name: &str) -> String {
    if KwTy::build(name).is_ok() {
        format!("`{}`", name)
    } else {
        name.to_string()
    }
}

/// Source spelling of a keyword. Symbol-shaped keywords are table-driven;
/// word-shaped ones derive from the Debug name (compound words lose the
/// underscore: `CallExt` → `callext`, `Self_` → `self`).
pub fn kw_source_spelling(k: KwTy) -> String {
    let s = match k {
        KwTy::Arrow => "->",
        KwTy::DColon => "::",
        KwTy::Colon => ":",
        KwTy::Dot => ".",
        KwTy::Assign => "=",
        KwTy::AsgAdd => "+=",
        KwTy::AsgSub => "-=",
        KwTy::AsgMul => "*=",
        KwTy::AsgDiv => "/=",
        KwTy::LineCms => "//",
        KwTy::BlkCmsL => "/*",
        KwTy::BlkCmsR => "*/",
        other => {
            return format!("{:?}", other).to_ascii_lowercase().replace('_', "");
        }
    };
    s.to_string()
}

/// Source spelling of a keyword for error messages. Symbol-shaped keywords
/// are table-driven; word-shaped ones derive from the Debug name (compound
/// words lose the underscore: `CallExt` → `callext`, `Self_` → `self`).
fn kw_desc(k: KwTy) -> String {
    kw_source_spelling(k)
}

pub fn irnode_to_lang_with_sourcemap<X: PrintExtension>(
    block: IRNodeArray<X>,
    smap: &SourceMap,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    let mut opt = PrintOption::new("  ", 0);
    opt.map = Some(smap);
    Ok(Formater::new(&opt, policy.clone()).print(&block))
}

pub fn irnode_to_lang<X: PrintExtension>(
    block: IRNodeArray<X>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    let mut opt = PrintOption::new("  ", 0);
    opt.recover_literals = true;
    opt.simplify_numeric_as_suffix = true;
    Ok(Formater::new(&opt, policy.clone()).print(&block))
}

pub use crate::rt::SourceMap;

/// vmwire parses a sequence up to EOF, rejecting any incomplete final node.
fn parse_ir_body(ircode: &[u8]) -> VmrtRes<IRNodeArray> {
    let mut seek = 0;
    let block = parse_ir_block(ircode, &mut seek)?;
    debug_assert_eq!(seek, ircode.len());
    Ok(block)
}

/// Decompile serialized IR to fitsh text. `map` supplies source names (libs,
/// functions, slots, consts) for maximum readability; `None` degrades to
/// structural names. Codec-safe.
pub fn format_ircode_to_lang(
    ircode: &[u8],
    map: Option<&SourceMap>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    format_ircode_to_lang_indent(ircode, map, "  ", policy)
}

/// [`format_ircode_to_lang`] with an explicit indent unit (`fitshc show
/// --tab` decompiles with tabs; the default remains two spaces).
pub fn format_ircode_to_lang_indent(
    ircode: &[u8],
    map: Option<&SourceMap>,
    indent: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    let block = parse_ir_body(ircode)?;
    Ok(format_ir_body(&block, map, indent, policy))
}

/// Print a standalone body with optional names. The operations already
/// include any assertion, abort or require rewrites. Recompile the text
/// with native assertions and require rewriting disabled.
pub fn format_ir_body<X: PrintExtension>(
    block: &IRNodeArray<X>,
    map: Option<&SourceMap>,
    indent: &str,
    policy: &chain_policy::ChainPolicy,
) -> String {
    format_ir_body_for(block, map, indent, policy, Default::default())
}

pub fn format_ir_body_for<X: PrintExtension>(
    block: &IRNodeArray<X>,
    map: Option<&SourceMap>,
    indent: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
) -> String {
    let opt = body_print_options(map, indent);
    Formater::new(&opt, policy.clone())
        .with_hosts(hosts)
        .print(block)
}

/// Print only what the function defines, omitting a verified prelude that
/// the caller will generate again. Supply the same declarations during
/// recompilation, including the call signatures for ambiguous nil/tuple data.
/// As with [`format_ir_body`], apply source rewrites only on the first parse.
pub fn format_ir_body_in<X: PrintExtension>(
    block: &IRNodeArray<X>,
    map: Option<&SourceMap>,
    indent: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
    declarations: BodyDeclarations<'_>,
) -> Ret<String> {
    if block.inst != Bytecode::IRBLOCK {
        return fail!("expected a function body root");
    }
    let mut opt = body_print_options(map, indent);
    opt.declarations = declarations;
    let result = Formater::new(&opt, policy.clone())
        .with_hosts(hosts)
        .print(block);
    if let Some(message) = opt.take_print_error() {
        return Err(sys::err(message));
    }
    Ok(result)
}

fn body_print_options<'a>(map: Option<&'a SourceMap>, indent: &'a str) -> PrintOption<'a> {
    let mut opt = PrintOption::new(indent, 0);
    if let Some(map) = map {
        opt.map = Some(map);
        // Named display mode: resolve lib aliases inline (`AMM.swap` instead of
        // `ext(1).swap`) and emit the `lib Name = idx: address` prelude so the
        // alias→index binding sits auditable right above the code.
        opt.resolve_lib_alias = true;
        opt.emit_lib_prelude = true;
    }
    opt.trim_root_block = true;
    opt.trim_head_alloc = true;
    opt.trim_param_unpack = true;
    opt.hide_default_call_argv = true;
    opt.call_short_syntax = true;
    opt.flatten_call_list = true;
    opt.flatten_array_list = true;
    opt.flatten_syscall_cat = true;
    opt.recover_literals = true;
    opt.simplify_numeric_as_suffix = true;
    opt
}

/// Security-oriented FitSH view for transaction review. It preserves the
/// serialized operation structure and numeric literals; callers may provide
/// labels separately, but they are intentionally not allowed to rewrite text.
pub fn format_ircode_to_review(ircode: &[u8], policy: &chain_policy::ChainPolicy) -> Ret<String> {
    let block = parse_ir_body(ircode)?;
    let opt = PrintOption::new("  ", 0);
    Ok(Formater::new(&opt, policy.clone()).print(&block))
}

pub fn ircode_to_lang_with_sourcemap(
    ircode: &[u8],
    smap: &SourceMap,
    policy: &chain_policy::ChainPolicy,
) -> Ret<String> {
    let block = parse_ir_body(ircode)?;
    irnode_to_lang_with_sourcemap(block, smap, policy)
}

pub fn ircode_to_lang(ircode: &[u8], policy: &chain_policy::ChainPolicy) -> Ret<String> {
    let block = parse_ir_body(ircode)?;
    irnode_to_lang(block, policy)
}

/// Structural IR tree view (node types and raw params), codec-safe. Lower
/// fidelity than fitsh text but never ambiguous — useful for debugging and
/// for rendering IR whose fitsh recovery fails.
pub fn ir_tree_text(ircode: &[u8]) -> Ret<String> {
    let block = parse_ir_body(ircode).map_err(|e| sys::Error::fault(e.to_string()))?;
    Ok(block.print())
}

pub fn format_ircode_for(
    ircode: &[u8],
    map: Option<&SourceMap>,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
    review: bool,
) -> Ret<String> {
    let block = parse_ir_body(ircode)?;
    if review {
        let opt = PrintOption::new("  ", 0);
        return Ok(Formater::new(&opt, policy.clone())
            .with_hosts(hosts)
            .print(&block));
    }
    Ok(format_ir_body_for(&block, map, "  ", policy, hosts))
}
