//! The shared function-body compile pipeline: every fitsh body (contract
//! functions, abstract hooks, call bodies, test units, kernel payloads)
//! funnels through [`compile_body_with_macros`] — macro expansion
//! ([`super::macro_expand`]), the auto-appended terminal `end`, the
//! hand-written-`param` guard, `Syntax` option wiring (libs, consts,
//! params, header call checks, unit splices, struct environment), the
//! parse, then target-specific emission with explicit body metadata.
//!
//! Dependency direction: token/AST work below this module is
//! [`crate::lang::Syntax`]; the wrapper family above (`compile_body`,
//! `compile_unit_body`, `compile_body_with_spans`,
//! the call-body entries in [`super::call_body`]) only projects caller
//! shapes onto this one pipeline.

use super::state::MacroDef;
use crate::FitIR;

use crate::ir::IRNodeArray;
use crate::lang::Syntax;
use crate::lang::syntax::{AssertMode, ParserEmit};
use crate::rt::{KwTy, SourceMap, Token, TokenSpan, verify_bytecodes};
use crate::value::ValueTy;
use field::Address;
use sys::Ret;
use vmwire::rt::verify::VerifyEntryStack;

/// Compiled code result - either IR codes or bytecodes
pub enum CompiledCode {
    IrCode(Vec<u8>),
    Bytecode(Vec<u8>),
}

pub use crate::lang::syntax::{GuardLevel, StructEnv};

/// One projected lib binding of a compile unit: `(name, slot, address)`
/// (plan §domain-table: call indexes are fixed when the unit projects its domain
/// table, so the slot rides the binding, not the list position). Ascending
/// projections pass `slot` = list position (the historical law — contract
/// library rows, maincall referenced contracts); injected bindings pass
/// their fixed band slots (`debug` segments' `main` = 255 / `test` = 254).
pub type LibSlotEntry = (String, u8, Option<Address>);

/// Project ascending `(name, address)` lib bindings to the slot-entry form
/// (slot = list position, address always present) — the historical law the
/// contract/abstract-function callers and the pre-slot compile wrappers
/// share.
pub(super) fn libs_to_slot_entries(libs: &[(String, Address)]) -> Vec<LibSlotEntry> {
    libs.iter()
        .enumerate()
        .map(|(i, (n, a))| (n.clone(), i as u8, Some(*a)))
        .collect()
}

/// instruction / local-slot statistics of one compiled body's runtime
/// bytecode — the numbers `fitshc fn --stats` and `fn --all --json` report.
/// Derived purely from the decoded instruction stream, so it works for both
/// encodings (bytecode bodies and converted IR bodies) without touching the
/// compiler's signatures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BodyStats {
    /// Number of decoded instructions.
    pub instructions: usize,
    /// Highest local slot index touched + 1 (0 when the body uses no slots).
    pub slots: usize,
}

/// decode `codes` and count instructions plus the local-slot high-water
/// mark (GET0..GET3, GET/PUT/ALLOC immediates, XOP/XLG operand marks).
pub fn runtime_bytecode_stats(codes: &[u8]) -> Ret<BodyStats> {
    use crate::rt::Bytecode::*;
    let insts = crate::rt::decode_bytecode(codes)?;
    let mut slots = 0usize;
    for inst in &insts {
        match inst.op {
            GET0 | GET1 | GET2 | GET3 => {
                slots = slots.max((inst.op as u8 - GET0 as u8) as usize + 1);
            }
            GET | PUT | ALLOC => {
                if let Some(&s) = inst.imm.first() {
                    slots = slots.max(s as usize + 1);
                }
            }
            XOP => {
                if let Some(&m) = inst.imm.first() {
                    let (_, idx) = crate::rt::decode_local_operand_mark(m);
                    slots = slots.max(idx as usize + 1);
                }
            }
            XLG => {
                if let Some(&m) = inst.imm.first() {
                    let (_, idx) = crate::rt::decode_local_logic_mark(m);
                    slots = slots.max(idx as usize + 1);
                }
            }
            _ => {}
        }
    }
    Ok(BodyStats {
        instructions: insts.len(),
        slots,
    })
}

/// Compile function/abstract body tokens to IR or bytecode
pub fn compile_body(
    body_tokens: Vec<Token>,
    args: Vec<(String, ValueTy)>,
    libs: &[(String, Address)],
    consts: &[(String, Box<FitIR>)],
    is_ircode: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(IRNodeArray, CompiledCode, SourceMap)> {
    compile_body_with_spans(body_tokens, &[], args, libs, consts, is_ircode, policy)
}

/// compile one
/// function body with a unit's spliceable functions injected. This is the
/// entry a second backend (the test driver) uses to compile arbitrary
/// unit compositions (a test-root body + inline helpers, a main-call
/// template + its callees) — the driver decides the unit by passing the
/// function list; the compiler has a single resolution order and no
/// kind-specific branch.
// P1 exception (clippy::too_many_arguments): internal fitshc→vm compile-pipeline channel (tokens/spans/cap/audit bits); a local refactor would ripple across the whole compile chain
#[allow(clippy::too_many_arguments)]
pub fn compile_unit_body(
    body_tokens: Vec<Token>,
    spans: &[TokenSpan],
    args: Vec<(String, ValueTy)>,
    libs: &[LibSlotEntry],
    consts: &[(String, Box<FitIR>)],
    is_ircode: bool,
    macros: &[MacroDef],
    file: Option<&str>,
    call_table: &crate::rt::HeaderCallTable,
    unit_fns: Vec<crate::lang::SpliceFn>,
    structs: &StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(IRNodeArray, CompiledCode, SourceMap)> {
    BodyOptions {
        args,
        spans,
        libs,
        consts,
        macros,
        file,
        call_table: Some(call_table),
        unit_fns,
        structs: Some(structs),
        ..Default::default()
    }
    .compile(body_tokens, is_ircode, policy)
    .map(CompiledBody::into_parts)
}

/// same with the tokenizer's parallel span table (positions in
/// error messages only; the token stream and output are identical).
pub fn compile_body_with_spans(
    body_tokens: Vec<Token>,
    spans: &[TokenSpan],
    args: Vec<(String, ValueTy)>,
    libs: &[(String, Address)],
    consts: &[(String, Box<FitIR>)],
    is_ircode: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(IRNodeArray, CompiledCode, SourceMap)> {
    BodyOptions {
        args,
        spans,
        libs: &libs_to_slot_entries(libs),
        consts,
        ..Default::default()
    }
    .compile(body_tokens, is_ircode, policy)
    .map(CompiledBody::into_parts)
}

/// Function entries receive an argument value even for a zero-argument
/// signature. Main calls begin with an empty stack.
#[derive(Default, Copy, Clone, Eq, PartialEq)]
pub(super) enum BodyEntry {
    #[default]
    Function,
    MainCall,
}

impl BodyEntry {
    fn stack(self) -> VerifyEntryStack {
        match self {
            Self::MainCall => VerifyEntryStack::Empty,
            Self::Function => VerifyEntryStack::Argv,
        }
    }
}

/// Declaration-specific input to the common front end. None of the
/// collections or flags implies a target or a different entry convention.
#[derive(Default)]
pub(super) struct BodyOptions<'a> {
    pub hosts: vmwire::catalog::HostInterface,
    pub args: Vec<(String, ValueTy)>,
    pub libs: &'a [LibSlotEntry],
    pub consts: &'a [(String, Box<FitIR>)],
    pub macros: &'a [MacroDef],
    pub spans: &'a [TokenSpan],
    pub file: Option<&'a str>,
    pub call_table: Option<&'a crate::rt::HeaderCallTable>,
    pub entry: BodyEntry,
    pub unit_fns: Vec<crate::lang::SpliceFn>,
    pub assert_mode: AssertMode,
    pub require_as_assert: bool,
    pub structs: Option<&'a StructEnv>,
}

/// Only the two checked paths below construct this token. Builders consuming
/// it can store the bytes directly. Raw user-supplied input still goes through
/// the public validating builder methods.
pub(crate) struct VerifiedCode(CompiledCode);
impl VerifiedCode {
    pub(crate) fn into_code(self) -> CompiledCode {
        self.0
    }
}

pub(super) struct CompiledBody {
    pub parsed: ParserEmit,
    pub code: VerifiedCode,
}

impl CompiledBody {
    pub(super) fn into_parts(self) -> (IRNodeArray, CompiledCode, SourceMap) {
        (
            self.parsed.irnode,
            self.code.into_code(),
            self.parsed.source_map,
        )
    }
}

pub(super) struct BytecodeBody {
    pub parsed: ParserEmit,
    pub bytes: Vec<u8>,
    pub assertions: Vec<crate::ir::AssertSite>,
}

// Keep the established compiler wording and the VM code together. A caller
// can add declaration context without matching the formatted diagnostic.
pub(crate) fn body_error(e: crate::rt::ItrErr) -> sys::Error {
    vmwire::rt::from_itr(e.0.sys_code(), vmwire::rt::VM_OTHER, e.to_string())
}

impl BodyOptions<'_> {
    pub(super) fn compile(
        self,
        tokens: Vec<Token>,
        is_ircode: bool,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<CompiledBody> {
        if is_ircode {
            let entry = self.entry.stack();
            let parsed = compile_body_with_macros(tokens, self, policy)?;
            let encoded = crate::ir::encode_body(&parsed.irnode)?;
            // The chain entry already verifies the complete runtime stream.
            hvm_codegen::convert_ir_to_runtime_bytecode_with_entry(&encoded, entry)
                .map_err(body_error)?;
            Ok(CompiledBody {
                parsed,
                code: VerifiedCode(CompiledCode::IrCode(encoded)),
            })
        } else {
            let body = self.bytecode(tokens, policy)?;
            Ok(CompiledBody {
                parsed: body.parsed,
                code: VerifiedCode(CompiledCode::Bytecode(body.bytes)),
            })
        }
    }

    pub(super) fn bytecode(
        self,
        tokens: Vec<Token>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<BytecodeBody> {
        let entry = self.entry.stack();
        let mut parsed = compile_body_with_macros(tokens, self, policy)?;
        let (bytes, map) = crate::ir::emit_mapped(&parsed.irnode, &parsed.source_map, Some(entry))
            .map_err(body_error)?;
        let (references, assertions) = parsed.references.finish(&bytes, map).map_err(body_error)?;
        parsed.references = references;
        verify_bytecodes(&bytes).map_err(body_error)?;
        Ok(BytecodeBody {
            parsed,
            bytes,
            assertions,
        })
    }

    pub(super) fn kernel(
        self,
        tokens: Vec<Token>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<ParserEmit> {
        let entry = self.entry.stack();
        let body = compile_body_with_macros(tokens, self, policy)?;
        // Verification needs exact lengths, patched jump offsets and stack
        // effects. Keep that check, but never build a second target artifact,
        // record relocation sites, or collect traced code ranges for RV64.
        let vm = crate::ir::lower_body(&body.irnode).map_err(body_error)?;
        hvm_codegen::verify_body_with_entry(&vm, entry).map_err(body_error)?;
        Ok(body)
    }
}

fn compile_body_with_macros(
    body_tokens: Vec<Token>,
    options: BodyOptions<'_>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<ParserEmit> {
    let BodyOptions {
        hosts,
        args,
        libs,
        consts,
        macros,
        spans,
        file,
        call_table,
        entry,
        unit_fns,
        assert_mode,
        require_as_assert,
        structs,
    } = options;
    // Function/abstract bodies may omit the trailing terminator HVM requires
    // (rt::ensure_terminal_instruction): append a virtual `end` statement. The
    // parser's redundant-terminal-end skipping absorbs it whenever the body
    // already ends with `return`/`abort`/`throw`/`end`/`codecall` (or an
    // if/else whose branches all terminate), so hand-written terminators are
    // never duplicated and emitted code stays byte-identical.
    // Macro-private names must also avoid symbols injected outside the body:
    // unused parameters, library aliases, and contract constants.
    let mut reserved_names: Vec<String> = args.iter().map(|(name, _)| name.clone()).collect();
    reserved_names.extend(libs.iter().map(|(name, _, _)| name.clone()));
    reserved_names.extend(consts.iter().map(|(name, _)| name.clone()));

    // keep the span table in lockstep while macros splice tokens;
    // expanded tokens inherit the invocation site's position.
    let (mut body_tokens, mut spans) =
        super::macro_expand::expand_macros_with_spans(body_tokens, spans, macros, &reserved_names)?;
    // The auto-appended terminal `end` is synthesized: span NONE (line 0).
    body_tokens.push(Token::Keyword(KwTy::End));
    spans.push(TokenSpan::NONE);
    let has_manual_param_block = body_tokens
        .iter()
        .any(|tk| matches!(tk, Token::Keyword(KwTy::Param)));
    // A hand-written `param { .. }` block IS the parameter
    // prelude (the decompiler emits it for self-contained bodies, which
    // recompile with an empty declared signature) — combining it with
    // typed parameters would bind the names twice.  Compile-time error,
    // not a silent double prelude.
    if has_manual_param_block && !args.is_empty() {
        return Err(sys::err(
            "hand-written `param { .. }` block combined with declared typed parameters: \
             the param block replaces the generated prelude — recompile decompiled \
             bodies with an empty signature, or drop the param block from a \
             typed signature body",
        ));
    }
    let mut syntax = Syntax::new_with_spans_at(body_tokens, spans, file.map(|f| f.to_string()))
        .with_hosts(hosts)
        .with_assert_mode(assert_mode);
    if require_as_assert {
        syntax = syntax.with_require_as_assert(true);
    }

    if !libs.is_empty() {
        if libs.len() > u8::MAX as usize {
            return fail!("too many contract libs: max {}", u8::MAX);
        }
        syntax = syntax.with_libs(libs.to_vec());
    }
    if !consts.is_empty() {
        syntax = syntax.with_consts(consts.to_vec());
    }
    syntax = syntax
        .with_params(args, has_manual_param_block || entry == BodyEntry::MainCall)
        .with_unit_fns(unit_fns);

    // Framed argument checks use every available signature, even when
    // --header-check disables name checks and external header loading.
    if let Some(call_table) = call_table
        && (call_table.enabled
            || call_table.has_lookup_tables()
            || !call_table.own_funcs.is_empty())
    {
        syntax = syntax.with_header_checks(call_table.clone());
    }

    if let Some(structs) = structs
        && (!structs.schemas.is_empty() || !structs.param_l1.is_empty() || structs.ret_l1.is_some())
    {
        syntax = syntax.with_structs(structs.clone());
    }

    syntax.parse_body(policy)
}
