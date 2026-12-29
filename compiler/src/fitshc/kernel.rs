//! Native fitsh-body rv64im kernel compilation.
//!
//! A `function rv64im <name>(...) { <fitsh body> }` declaration compiles the
//! body through the ordinary fitsh front end ([`BodyOptions::kernel`])
//! and lowers the resulting IR with the prototype RV64IM backend
//! ([`crate::ir::rv64`]) into an admitted calc container — no rust toolchain
//! involved. The pinned translatable subset of the backend defines what a
//! kernel body may contain; anything outside it is a compile-time error that
//! names the offending opcode.
//!
//! Both call paths share this entry:
//!
//! * the pure library path (`compile_with_rv64im` without an
//!   `external_rv64im` entry) lowers with [`Rv64imBodyMeta::default`];
//! * the CLI pre-lowers with metadata parsed from the body's leading
//!   `// fitshc:` comment block and injects the bytes via `external_rv64im`,
//!   so the same parser code runs in both cases.

use crate::calc::container::{self, CalcContainer};
use crate::ir::rv64::{self, ARENA_SIZE_MAX, Rv64Mode};
use crate::lang::Tokenizer;
use crate::rt::Bytecode;
use crate::rt::{SpaceCap, Token, TokenSpan};
use crate::value::ValueTy;
use field::Address;
use sys::Ret;

use super::compile_body::{BodyOptions, libs_to_slot_entries};
use super::state::MacroDef;

/// Build metadata for a fitsh kernel body (the `// fitshc:` equivalent).
///
/// Defaults: the smallest-code lowering (`ImcRemap`, consensus profile 2),
/// L1-sized IO defaults (`call_data_size` / `value_size` magnitudes) and a
/// 64 KiB memory window — the arena is declared at its maximum and the
/// kernel traps on exhaustion (a bounded-kernel guarantee, not a leak).
/// These are default sizes, not admission limits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rv64imBodyMeta {
    /// Lowering mode. `Im` emits uncompressed profile 0; `Imc` and
    /// `ImcRemap` emit compressed profile 2 (`ImcRemap` is strictly
    /// smaller and is the default).
    pub mode: Rv64Mode,
    pub input_max: u16,
    pub output_max: u16,
    pub mem_kib: u32,
}

impl Default for Rv64imBodyMeta {
    fn default() -> Self {
        Self {
            mode: Rv64Mode::ImcRemap,
            input_max: SpaceCap::new(0).call_data_size as u16,
            output_max: SpaceCap::new(0).value_size as u16,
            mem_kib: 64,
        }
    }
}

/// Format ceiling for packing and verifying a calc container: the container
/// format's own maximum (the largest values the encoder and the verifier
/// accept), not a chain resource limit. The whole compiler build path (rust
/// kernels, `.hcf1`/`.elf` artifacts, fitsh kernel bodies) packs against
/// this single source; deploy-time capacity checks are independent of it.
pub fn format_space_cap() -> SpaceCap {
    let mut cap = SpaceCap::new(0);
    cap.calc_mem_kib_max = container::CALC_MEM_KIB_ENGINE_MAX;
    cap.calc_image_max = u16::MAX as usize;
    cap.call_data_size = u16::MAX as usize;
    cap.value_size = u16::MAX as usize;
    cap
}

impl Rv64imBodyMeta {
    /// Container profile byte for the lowering mode.
    pub fn profile_byte(&self) -> u8 {
        match self.mode {
            Rv64Mode::Im => container::CALC_PROFILE_RV64IM,
            _ => container::CALC_PROFILE_RV64IMC,
        }
    }

    // Golden C8: the former `validate` compile-time pre-check of the
    // declared IO/memory sizes is retired — packing and verification catch
    // every out-of-range declaration deterministically (see the t7_c8_* tests).
}

/// Compile one fitsh kernel body to verified calc-container bytes.
///
/// `body_tokens` are the tokens inside the braces (no `// fitshc:` comments —
/// the tokenizer already dropped them; metadata arrives via `meta`).
/// `arg_name` is the declared parameter name (`Some` for the
/// `(data: bytes)` form); the IR-level prelude binds it to slot 0 and the
/// lowering maps that slot to the ABI input registers.
// P1 exception (clippy::too_many_arguments): internal fitshc→vm compile-pipeline channel (tokens/spans/cap/audit bits); a local refactor would ripple across the whole compile chain
#[allow(clippy::too_many_arguments)]
pub fn compile_rv64im_body_kernel(
    name: &str,
    body_tokens: Vec<Token>,
    arg_name: Option<&str>,
    libs: &[(String, Address)],
    consts: &[(String, Box<crate::ir::FitIR>)],
    macros: &[MacroDef],
    meta: &Rv64imBodyMeta,
    cap: &SpaceCap,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    compile_rv64im_body_kernel_with_spans(
        name,
        body_tokens,
        &[],
        arg_name,
        libs,
        consts,
        macros,
        meta,
        cap,
        policy,
    )
}

/// same with the tokenizer's parallel span table — body-level
/// errors (`cannot find symbol`, subset rejects, …) carry `{line}:{col}`.
/// Token stream and compiled bytes are identical to
/// [`compile_rv64im_body_kernel`].
#[allow(clippy::too_many_arguments)]
pub fn compile_rv64im_body_kernel_with_spans(
    name: &str,
    body_tokens: Vec<Token>,
    body_spans: &[TokenSpan],
    arg_name: Option<&str>,
    libs: &[(String, Address)],
    consts: &[(String, Box<crate::ir::FitIR>)],
    macros: &[MacroDef],
    meta: &Rv64imBodyMeta,
    cap: &SpaceCap,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    compile_rv64im_body_kernel_at(
        name,
        body_tokens,
        body_spans,
        arg_name,
        libs,
        consts,
        macros,
        meta,
        cap,
        None,
        // the public span-table API keeps the mainline behavior —
        // an empty struct table (external callers).
        &Default::default(),
        policy,
    )
}

/// variant with the source-file name for `{file}:{line}:{col}`
/// error prefixes (CLI entry).
///
/// `structs` is the unit's struct table under the real
/// D-S20 scope law — the file-level table plus the containing block's table,
/// built by `parse_top::kernel_struct_env_for_kernel` (CLI pre-lowering) or
/// `ParseState::struct_env_for_kernel` (library path). Before C3 the
/// hard-coded empty table here made the struct grammar invisible inside
/// kernel bodies (the C3 root cause ①). The public span-table APIs
/// ([`compile_rv64im_body_kernel`] / [`compile_rv64im_body_kernel_with_spans`])
/// keep the mainline behavior — an empty table — for external callers.
#[allow(clippy::too_many_arguments)]
pub fn compile_rv64im_body_kernel_at(
    name: &str,
    body_tokens: Vec<Token>,
    body_spans: &[TokenSpan],
    arg_name: Option<&str>,
    libs: &[(String, Address)],
    consts: &[(String, Box<crate::ir::FitIR>)],
    macros: &[MacroDef],
    meta: &Rv64imBodyMeta,
    cap: &SpaceCap,
    file: Option<&str>,
    structs: &super::compile_body::StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Ret<Vec<u8>> {
    compile_kernel_with_references(
        name,
        body_tokens,
        body_spans,
        arg_name,
        libs,
        consts,
        macros,
        meta,
        cap,
        file,
        structs,
        policy,
    )
    .map(|(image, _)| image)
}

/// Contract compilation must account for references used by a native
/// kernel even though its image is not a bytecode relocation target.
#[allow(clippy::too_many_arguments)]
pub(super) fn compile_kernel_with_references(
    name: &str,
    body_tokens: Vec<Token>,
    body_spans: &[TokenSpan],
    arg_name: Option<&str>,
    libs: &[(String, Address)],
    consts: &[(String, Box<crate::ir::FitIR>)],
    macros: &[MacroDef],
    meta: &Rv64imBodyMeta,
    cap: &SpaceCap,
    file: Option<&str>,
    structs: &super::compile_body::StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(Vec<u8>, std::collections::BTreeMap<String, usize>)> {
    // Golden C8: the container-format ceiling is NOT re-checked here —
    // the declared sizes ride into packing and the pack/verify stage rejects
    // any out-of-range value deterministically (decode's invariants /
    // verify_header: `mem_kib out of range`, `io size invalid`, `not
    // admitted`). No compile-time pre-check, no silent pass.
    let args: Vec<(String, ValueTy)> = arg_name
        .map(|n| (n.to_string(), ValueTy::Bytes))
        .into_iter()
        .collect();
    let body = BodyOptions {
        args,
        libs: &libs_to_slot_entries(libs),
        consts,
        macros,
        spans: body_spans,
        file,
        structs: Some(structs),
        ..Default::default()
    }
    .kernel(body_tokens, policy)
    .map_err(|e| sys::Error::fault(format!("rv64im kernel '{name}': {e}")))?;
    // Arena budget: the memory window is [CODE_BASE, CODE_BASE + mem_kib·1K)
    // and the arena must end far enough below the IO+stack region that the
    // layout fits (guest_end + guard + stack ≤ output_base, with up to 15 B
    // of alignment loss on each IO base). ARENA_SIZE_MAX is the calibration
    // for the L1 ceilings with small IO; a large input/output declaration
    // shrinks the arena (kernels trap on exhaustion instead of failing
    // admission).
    let arena_budget = crate::calc::container::conservative_guest_budget(
        u64::from(meta.mem_kib) * 1024,
        rv64::ARENA_BASE - crate::calc::container::CODE_BASE,
        u64::from(meta.input_max),
        u64::from(meta.output_max),
    );
    if arena_budget < 1024 {
        return fail!(
            "rv64im kernel '{name}': mem_kib {} leaves no arena room (need ≥ {} KiB total)",
            meta.mem_kib,
            (rv64::ARENA_BASE
                + meta.input_max as u64
                + meta.output_max as u64
                + crate::calc::CALC_MIN_FREE_RW_GAP
                + 1024
                + 64)
                .div_ceil(1024)
        );
    }
    let arena_size = ARENA_SIZE_MAX.min(arena_budget);
    // task 7: the per-grow heap segment cap rides the same parameter
    // channel as the arena budget — the live SpaceCap field, never a
    // kernel-side literal
    let lo = rv64::lower_body_mode_arena_heap(
        &body.irnode,
        arg_name.is_some(),
        meta.mode,
        arena_size,
        cap.heap_grow_segment,
        policy,
    )
    .map_err(|mut e| {
        e.msg = format!("rv64im kernel '{name}': {}", annotate_backend_reject(&e));
        e
    })?;
    let (_, buf) = lo
        .pack_image(
            cap,
            meta.mem_kib,
            meta.input_max,
            meta.output_max,
            meta.profile_byte(),
        )
        .map_err(|e| sys::Error::fault(format!("rv64im kernel '{name}': {e}")))?;
    Ok((buf, body.references.ref_counts))
}

/// Tokenize raw fitsh body source (`Tokenizer::parse` with the error mapped
/// to a fault). Convenience for callers that hold kernel body TEXT and need
/// the token stream the `compile_rv64im_body_kernel*` family consumes; no
/// span table is produced (use `Tokenizer::parse_with_spans` when spans are
/// needed).
pub fn tokenize_body(body: &str, policy: &chain_policy::ChainPolicy) -> Ret<Vec<Token>> {
    Tokenizer::new(body.as_bytes(), policy.clone())
        .parse()
        .map_err(|e| sys::Error::fault(e.to_string()))
}

/// Translate only reasons provided by the lowering site. A filename, a
/// function name or a message that happens to resemble a known rejection
/// can never select a hint.
pub fn annotate_backend_reject(error: &sys::Error) -> String {
    let reason = error
        .value
        .as_deref()
        .and_then(|v| v.downcast_ref::<rv64::LowerReject>());
    match reason {
        Some(rv64::LowerReject::RegisterDepth) => format!(
            "{error}; hint: split the expression with intermediate variables \
             (e.g. `var t1 = a + b`) so fewer operands are live at once"
        ),
        Some(rv64::LowerReject::Opcode(op)) => match op_construct(*op) {
            Some((desc, hint)) => {
                format!("the kernel subset does not support {desc}; hint: {hint}")
            }
            None => error.to_string(),
        },
        _ => error.to_string(),
    }
}

/// IR opcode → the user-facing source construct it comes from,
/// with an actionable hint. Conservative table: only opcodes whose source
/// construct is unambiguous. `**` (POW) is in the subset, so no entry is
/// needed for it despite doc 66 §3's provisional `IRPOW` name.
///
/// the compo-list shape set LOWERS in-shape
/// (`[e0..eN-1]` creation / `[]` / append / item_get / clear / length /
/// has_key on list VARIABLES). T17 (the arena container model) added the
/// general list VALUE forms — alias/re-bind/CLONE, nested elements (the
/// runtime CastBeValueFail 506 face), TAKEFIRST/TAKELAST, MERGE, the true
/// shifting INSERT/REMOVE, KEYS/VALUES(list) (CompoOpNotMatch 514), list
/// EQ/NEQ, the list cast/ordered-compare/XOP fault faces and the CHOOSE
/// descriptor select. The rows below describe only the shapes that still
/// reject (non-variable receivers, unrepresentable element widths, may-Nil
/// stores, tuples).
const OP_CONSTRUCT: &[(Bytecode, &str, &str)] = &[
    (
        Bytecode::ITEMGET,
        // doc 73 E6 correction: `data[i]` on a bytes receiver is a RUNTIME
        // CompoOpNotMatch(514) on the interpreter, not an indexing form —
        // the kernel subset rejects it at compile time instead
        "indexing a value that is not a list variable (`data[i]` indexes \
         bytes, which the interpreter rejects at run time)",
        "read fixed byte positions with `byte(data, i)`, take whole ranges \
         with buf_left/buf_right/cut, and index only list variables \
         (`var l = [..]; l[i]`)",
    ),
    (
        Bytecode::PACKLIST,
        "a list construction that escapes the supported list shapes (more \
         items than the block budget (128 at u8..u64 width, 64 at u128 \
         width), mixed element widths, or an element that may be Nil)",
        "lists support up to 128 unconditional uint elements at u8..u64 \
         width (64 at u128 width) — make every element an \
         unconditionally-assigned uint of one width",
    ),
    (
        Bytecode::NEWLIST,
        "an empty list literal (`[]` / new_list()) used as a value instead \
         of bound to a variable",
        "bind the list first (`var w = []`) and mutate it with append/clear",
    ),
    (
        Bytecode::APPEND,
        "append into a value that is not a list variable",
        "append(l, v) requires `l` to be a list variable created with \
         `[..]` or `[]` (appending into expressions or parameters is not \
         supported)",
    ),
    (
        Bytecode::CLEAR,
        "clear of a value that is not a list variable",
        "clear(l) requires `l` to be a list variable created with `[..]` \
         or `[]`",
    ),
    (
        Bytecode::LENGTH,
        "length() of a value that is not a list variable",
        "length(l) requires `l` to be a list variable created with `[..]` \
         or `[]` (for byte strings use size(b))",
    ),
    (
        Bytecode::HASKEY,
        "has_key() of a value that is not a list variable",
        "has_key(l, i) requires `l` to be a list variable created with \
         `[..]` or `[]`",
    ),
    (
        Bytecode::INSERT,
        "an insertion into a value that is not a list or map variable, or a \
         list insert whose index or value is not a definite uint",
        "lists support `insert(l, i, v)` with a u64 index and a u64 value \
         (pair it with remove(l, i) for a shifting edit); maps support \
         `insert(m, k, v)` freely",
    ),
    (
        Bytecode::PACKTUPLE,
        "tuple construction (tuple { .. })",
        "the kernel subset has no tuples — return values one at a time or pack \
         them into bytes",
    ),
    (
        Bytecode::CALL,
        "calling another contract function",
        "inline the callee's body, or move shared code into the kernel",
    ),
];

fn op_construct(op: Bytecode) -> Option<(&'static str, &'static str)> {
    OP_CONSTRUCT
        .iter()
        .find(|(name, _, _)| *name == op)
        .map(|(_, desc, hint)| (*desc, *hint))
}

/// Decode the compiled container (for artifact reporting).
pub fn decode_container(bytes: &[u8]) -> Ret<CalcContainer> {
    let (c, _) =
        container::CalcContainer::decode(bytes).map_err(|e| sys::Error::fault(e.to_string()))?;
    Ok(c)
}
