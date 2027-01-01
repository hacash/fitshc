//! The compile pipeline: `.fitsh` source (or a loader-pretokenized stream)
//! → contract + source maps, in up to two flavor passes.
//!
//! The public entry points translate caller options to [`UnitInputs`].
//! [`CompilationUnit`] prepares either one selected flavor or both for tests.
//! Dependency discovery and [`compile_unit`] share the selected tokens.
//! Every pass owns a parser, warnings and relocation records. The second
//! pass is skipped unless the source or an external body has flavor markers.

use sys::*;

use super::debug_flavor::{self, Flavor};
use super::parse_top::parse_top_level;
use super::state::{ConstOverride, ExternalBody, ExternalHeader, ParseState};
use crate::contract::Contract;
use crate::lang::Tokenizer;
use crate::rt::SourceMap;

/// Annotated compile outcome: output, warnings, optional (min,max) span.
type CompileAnnotateOut = (FitshCompileOutput, Vec<String>, Option<(u32, u32)>);

pub type FitshCompileOutput = (Contract, Vec<(String, SourceMap)>, String);

/// both artifacts of one source. Pass 1 (the debug flavor) always runs
/// and carries every debug statement, block and debug-half function — a
/// syntax error inside debug code fails every mode, release included. The
/// release artifact comes from a second parse of the token-stripped stream
/// (skipped entirely for sources without markers: the strip is
/// token-identical there, so pass 1 already *is* the release artifact).
/// `tests_*` carry the top-level test material of each flavor; the sections
/// themselves stay in both streams (the parser records and skips them), so
/// `tests_debug` and `tests_release` differ only in `contracts`.
pub struct FlavorCompile {
    pub debug: FitshCompileOutput,
    pub release: FitshCompileOutput,
    pub tests_debug: super::debug_section::TopLevelTests,
    pub tests_release: super::debug_section::TopLevelTests,
    /// marker scan of the source (debug-only / release-only function
    /// halves, marker presence). Sources without markers carry the default.
    pub info: debug_flavor::FlavorInfo,
    pub warnings: Vec<String>,
    /// relocation sources per flavor pass, so the
    /// table always describes the artifact it ships with. Feed the pass
    /// matching the shipped artifact to `build_burn_relocation` alongside
    /// that pass's `ContractSto`. The two fields are the same set when the
    /// source carries no flavor markers (pass 1 IS the release artifact
    /// there) and on single-flavor compiles.
    pub burn_sources_release: super::state::BurnSources,
    pub burn_sources_debug: super::state::BurnSources,
}

pub fn compile_with_rv64im_and_warnings(
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<(FitshCompileOutput, Vec<String>)> {
    compile_with_rv64im_and_warnings_at(None, code, external_rv64im, &[], &[], policy)
}

/// same compile with a source-file name for `{file}:{line}:{col}`
/// error prefixes. Token stream and compiled output are identical to
/// [`compile_with_rv64im_and_warnings`].
/// `external_bodies` carries the texts of bodyless declarations'
/// `.fi` body files (name → file+text); the vm reads no file system.
/// `external_headers` carries the sibling `<Name>.fitsh` header texts
/// of the entry's inherit / library references (name → file+text). They are
/// scanned for signatures only (contract name, function shapes, library
/// refs) — never compiled — and feed the cross-contract call checks.
pub fn compile_with_rv64im_and_warnings_at(
    file: Option<&str>,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    policy: &chain_policy::ChainPolicy,
) -> Ret<(FitshCompileOutput, Vec<String>)> {
    compile_inner(
        file,
        code,
        external_rv64im,
        external_bodies,
        external_headers,
        false,
        &[],
        policy,
    )
    .map(|(out, _, warnings)| (out, warnings))
}

/// compile plus the top-level test material — `debug <name> { .. }`
/// sections cut byte-exact from the source, `include` lines, and the contract
/// name (`None` for tests-only files). The compiled contract itself is
/// identical to [`compile_with_rv64im_and_warnings_at`]: debug sections are
/// skipped, so release artifacts never depend on test code.
///
/// The simulation path is on: `library [<name>]` / `inherit [<name>]` without
/// addresses compile against placeholder addresses (listed in
/// `TopLevelTests::unresolved_addrs`); pass `addr_overrides` (from a prior
/// pass plus the runner's deployed addresses) to fill them in.
/// `external_bodies` carries the texts of bodyless declarations' `.fi`
/// body files, same as [`compile_with_rv64im_and_warnings_at`].
/// `external_headers` carries the sibling `<Name>.fitsh` header texts,
/// same as [`compile_with_rv64im_and_warnings_at`].
pub fn compile_with_rv64im_and_tests_at(
    file: Option<&str>,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    addr_overrides: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<(
    FitshCompileOutput,
    super::debug_section::TopLevelTests,
    Vec<String>,
)> {
    compile_inner(
        file,
        code,
        external_rv64im,
        external_bodies,
        external_headers,
        true,
        addr_overrides,
        policy,
    )
}

fn compile_inner(
    file: Option<&str>,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    allow_tests_only: bool,
    addr_overrides: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<(
    FitshCompileOutput,
    super::debug_section::TopLevelTests,
    Vec<String>,
)> {
    let fc = compile_source(
        UnitInputs {
            file,
            code,
            external_rv64im,
            external_bodies,
            external_headers,
            addr_overrides,
            mode: UnitMode::select(allow_tests_only, false),
            placeholder_missing_consts: false,
            assert_lines: false,
            guard_level: crate::lang::syntax::GuardLevel::L2,
            require_as_assert: false,
            const_overrides: &[],
        },
        policy,
    )?;
    Ok((fc.release, fc.tests_debug, fc.warnings))
}

/// flavor-aware compile entry. Compiles the debug artifact (pass 1, all
/// debug code) and the release artifact (pass 2, debug code stripped at the
/// token layer) of one source, plus the top-level test material of each.
/// `allow_tests_only` opens the simulation path (tests-only files,
/// placeholder addresses for `library [<name>]` / `inherit [<name>]`).
pub fn compile_with_rv64im_flavor_at(
    file: Option<&str>,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    allow_tests_only: bool,
    addr_overrides: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    compile_with_rv64im_flavor_at_opts(
        file,
        code,
        external_rv64im,
        external_bodies,
        external_headers,
        allow_tests_only,
        addr_overrides,
        false,
        crate::lang::syntax::GuardLevel::L2,
        false,
        &[],
        policy,
    )
}

/// [`compile_with_rv64im_flavor_at`] with the opt-in
/// `assert_lines` compile option. `false` is bit-for-bit the pre-entry
/// (the wrapper above delegates here); `true` makes contract `assert`/`abort`
/// statements compile to `REQ <source line>, ..` so a failure receipt names
/// the contract's source line. Never armed by the build path.
/// Pretokenized input from the fitshc loader (`include` already spliced,
/// `TokenSpan::file` indexes `files`). `only` compiles that flavor alone;
/// `None` keeps both passes.
pub struct LoadedCompile {
    pub files: Vec<String>,
    pub file_lines: Vec<Vec<String>>,
    pub tokens: Vec<crate::rt::Token>,
    pub spans: Vec<crate::rt::TokenSpan>,
    pub only: Option<debug_flavor::Flavor>,
    /// Audit A1 IA-BUILD-04: the header/call-check master switch. `false`
    /// (`fitshc build --no-header-check`) disables the whole feature — the
    /// cross-contract header checks *and* the own-function / parent /
    /// library name & shape checks. `true` keeps the historical behavior;
    /// the non-loaded entries imply `true`.
    pub header_checks_enabled: bool,
}

// P1 exception (clippy::too_many_arguments): internal fitshc→vm compile-pipeline channel (tokens/spans/cap/audit bits); a local refactor would ripple across the whole compile chain
#[allow(clippy::too_many_arguments)]
pub fn compile_with_rv64im_flavor_loaded(
    file: Option<&str>,
    code: &str,
    loaded: LoadedCompile,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    allow_tests_only: bool,
    addr_overrides: &[(String, field::Address)],
    assert_lines: bool,
    // runtime guard level (plan §2.4 — default L2 at the
    // `GuardLevel` default; this parameter is the single channel from the
    // fitshc build/test configuration into the compiler).
    guard_level: crate::lang::syntax::GuardLevel,
    require_as_assert: bool,
    const_overrides: &[(String, ConstOverride)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    compile_with_rv64im_flavor_loaded_template(
        file,
        code,
        loaded,
        external_rv64im,
        external_bodies,
        external_headers,
        allow_tests_only,
        // Legacy wrapper: sim_addrlist = allow_tests_only (sim always
        // followed the tests mode), and no template compile — see
        // `UnitInputs`.
        allow_tests_only,
        addr_overrides,
        assert_lines,
        guard_level,
        require_as_assert,
        const_overrides,
        false,
        policy,
    )
}

/// [`compile_with_rv64im_flavor_loaded`] plus the
/// TEMPLATE-compile switch. `placeholder_missing_consts = true` lets a
/// value-less typed const bake its burn placeholder face instead of failing
/// on the missing override; the burn wiring compiles the template with the
/// flag on and an EMPTY binding chain, then burns the real bindings into the
/// relocation slots. The test-track compile cache keys the flag, so a
/// template entry never serves a binding-carrying compile (the CompileKey
/// template/instance split, plan task 8).
// P1 exception (clippy::too_many_arguments): internal fitshc→vm compile-pipeline channel (tokens/spans/cap/audit bits); a local refactor would ripple across the whole compile chain
#[allow(clippy::too_many_arguments)]
pub fn compile_with_rv64im_flavor_loaded_template(
    file: Option<&str>,
    code: &str,
    loaded: LoadedCompile,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    allow_tests_only: bool,
    // fsr/c9d review D3: see the `sim_addrlist` doc on `UnitInputs`.
    sim_addrlist: bool,
    addr_overrides: &[(String, field::Address)],
    assert_lines: bool,
    // runtime guard level (plan §2.4 — see the parameter doc on
    // `UnitInputs`).
    guard_level: crate::lang::syntax::GuardLevel,
    require_as_assert: bool,
    const_overrides: &[(String, ConstOverride)],
    placeholder_missing_consts: bool,
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    compile_unit(
        CompilationUnit::prepare(file, loaded)?,
        UnitInputs {
            file,
            code,
            external_rv64im,
            external_bodies,
            external_headers,
            addr_overrides,
            mode: UnitMode::select(allow_tests_only, sim_addrlist),
            assert_lines,
            guard_level,
            require_as_assert,
            const_overrides,
            placeholder_missing_consts,
        },
        policy,
    )
}

// P1 exception (clippy::too_many_arguments): internal fitshc→vm compile-pipeline channel (tokens/spans/cap/audit bits); a local refactor would ripple across the whole compile chain
#[allow(clippy::too_many_arguments)]
pub fn compile_with_rv64im_flavor_at_opts(
    file: Option<&str>,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    allow_tests_only: bool,
    addr_overrides: &[(String, field::Address)],
    assert_lines: bool,
    // runtime guard level; vm-internal callers pass
    // `GuardLevel::L2` unless they specifically test another level.
    guard_level: crate::lang::syntax::GuardLevel,
    require_as_assert: bool,
    const_overrides: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    let mapped: Vec<(String, ConstOverride)> = const_overrides
        .iter()
        .map(|(n, a)| (n.clone(), ConstOverride::Address(*a)))
        .collect();
    compile_source(
        UnitInputs {
            file,
            code,
            external_rv64im,
            external_bodies,
            external_headers,
            addr_overrides,
            mode: UnitMode::select(allow_tests_only, false),
            placeholder_missing_consts: false,
            assert_lines,
            guard_level,
            require_as_assert,
            const_overrides: &mapped,
        },
        policy,
    )
}

struct CompiledStream {
    output: FitshCompileOutput,
    tests: super::debug_section::TopLevelTests,
    warnings: Vec<String>,
    burn: super::state::BurnSources,
    body_markers: bool,
    // External bodies can be the only source of flavor markers. The parser
    // advances a cursor, so the original input can then be parsed again.
    tokens: Vec<crate::rt::Token>,
    spans: Vec<crate::lang::TokenSpan>,
}

fn compile_stream(
    inputs: &UnitInputs<'_>,
    unit: &CompilationUnit,
    flavor: Flavor,
    tokens: Vec<crate::rt::Token>,
    spans: Vec<crate::lang::TokenSpan>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<CompiledStream> {
    let UnitInputs {
        file,
        code,
        external_rv64im,
        external_bodies,
        external_headers,
        addr_overrides,
        const_overrides,
        guard_level,
        assert_lines,
        require_as_assert,
        mode,
        placeholder_missing_consts,
    } = *inputs;
    let mut state = ParseState::with_spans(tokens, spans, file.map(|f| f.to_string()));
    state.hosts = unit.hosts;
    state.files = unit.files.clone();
    state.file_lines = unit.file_lines.clone();
    state.header_checks_enabled = unit.header_checks_enabled;
    state.assert_lines = assert_lines;
    state.guard_level = guard_level;
    state.require_as_assert = require_as_assert;
    state.const_overrides = const_overrides.to_vec();
    state.placeholder_missing_consts = placeholder_missing_consts;
    state.allow_tests_only = mode == UnitMode::Tests;
    state.sim_addrlist = mode != UnitMode::Contract;
    state.addr_overrides = addr_overrides.to_vec();
    state.flavor = flavor;
    for (name, bytes) in external_rv64im {
        state
            .external_rv64im
            .insert((*name).to_string(), bytes.clone());
    }
    for body in external_bodies {
        state
            .external_bodies
            .insert(body.name.clone(), body.clone());
    }
    // header reject rules (contract name mismatch, inherit inside a
    // header, cycles) run before anything else, so a bad header never
    // reaches the contract parse.
    state.header_tables = super::collect::build_header_tables(external_headers, policy)?;

    parse_top_level(&mut state, policy)?;
    let tests = super::debug_section::extract_top_level_tests(code, &state, policy)?;

    let warnings = std::mem::take(&mut state.warnings);
    let unclaimed = std::mem::take(&mut state.unclaimed);
    // unit bucketing: every block flushed its address tables into the
    // per-unit sidecars at its own completion (parse_top's block loop) —
    // the sidecars are complete here.
    let burn_sources = super::state::BurnSources {
        burn_records: std::mem::take(&mut state.burn_records),
        const_declared_tys: std::mem::take(&mut state.const_declared_tys),
        unit_libs: std::mem::take(&mut state.unit_libs),
        unit_inherits: std::mem::take(&mut state.unit_inherits),
        const_def_dep_names: std::mem::take(&mut state.const_def_dep_names),
        unit_inline_addrs: std::mem::take(&mut state.unit_inline_addrs),
        const_compile_time_faces: std::mem::take(&mut state.const_compile_time_faces),
        lockscript_records: std::mem::take(&mut state.lockscript_burn_records),
        placeholder_consts: std::mem::take(&mut state.placeholder_consts),
        unclaimed,
    };
    Ok(CompiledStream {
        output: (state.contract, state.source_maps, state.contract_name),
        tests,
        warnings,
        body_markers: state.external_body_markers,
        burn: burn_sources,
        tokens: state.tokens,
        spans: state.spans,
    })
}

fn compile_source(
    inputs: UnitInputs<'_>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    let (tokens, spans) =
        Tokenizer::new(inputs.code.as_bytes(), policy.clone()).parse_with_spans()?;
    let unit = CompilationUnit::prepare(
        inputs.file,
        LoadedCompile {
            tokens,
            spans,
            files: vec![],
            file_lines: vec![],
            only: None,
            header_checks_enabled: true,
        },
    )?;
    compile_unit(unit, inputs, policy)
}

mod unit;
pub use unit::{CompilationUnit, UnitInputs, UnitMode};

/// Consume the exact token streams previously used to locate dependencies.
pub fn compile_unit(
    mut unit: CompilationUnit,
    inputs: UnitInputs<'_>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<FlavorCompile> {
    let mut tokens = std::mem::take(&mut unit.tokens);
    let mut spans = std::mem::take(&mut unit.spans);
    let second = unit
        .second
        .map(|(n, m)| (tokens.split_off(n), spans.split_off(m)));
    let mut info = std::mem::take(&mut unit.first_info);
    let CompiledStream {
        output: debug,
        tests: tests_debug,
        mut warnings,
        burn: burn_sources_debug,
        body_markers,
        tokens,
        spans,
    } = compile_stream(
        &inputs,
        &unit,
        unit.only.unwrap_or(Flavor::Debug),
        tokens,
        spans,
        policy,
    )?;
    info.markers_present |= body_markers;
    if unit.only.is_some() || !info.markers_present {
        return Ok(FlavorCompile {
            release: debug.clone(),
            debug,
            tests_release: tests_debug.clone(),
            tests_debug,
            info,
            warnings,
            burn_sources_release: burn_sources_debug.clone(),
            burn_sources_debug,
        });
    }
    let (tokens, spans) = second.unwrap_or((tokens, spans));
    let pass = compile_stream(&inputs, &unit, Flavor::Release, tokens, spans, policy)?;
    warnings.extend(pass.warnings);
    let mut seen = std::collections::HashSet::new();
    warnings.retain(|w| seen.insert(w.clone()));
    Ok(FlavorCompile {
        debug,
        release: pass.output,
        tests_debug,
        tests_release: pass.tests,
        info,
        warnings,
        burn_sources_debug,
        burn_sources_release: pass.burn,
    })
}
pub fn compile_with_warnings(
    code: &str,
    policy: &chain_policy::ChainPolicy,
) -> Ret<(FitshCompileOutput, Vec<String>)> {
    compile_with_rv64im_and_warnings(code, &[], policy)
}

pub fn compile_with_rv64im(
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FitshCompileOutput> {
    let (output, _) = compile_with_rv64im_and_warnings(code, external_rv64im, policy)?;
    Ok(output)
}

/// Compile with inherit/library name → address bindings (fitsh.toml `[addr]`
/// / `--addr` / tests). `compile` is this with an empty table.
pub fn compile_with_names(
    code: &str,
    addrs: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FitshCompileOutput> {
    compile_with_rv64im_flavor_at_opts(
        None,
        code,
        &[],
        &[],
        &[],
        false,
        addrs,
        false,
        crate::lang::syntax::GuardLevel::L2,
        false,
        &[],
        policy,
    )
    .map(|fc| fc.release)
}

/// compile with a source-file name so errors carry
/// `{file}:{line}:{col}: ` prefixes (CLI entry).
/// `external_bodies` supplies the texts of the contract's bodyless
/// declarations (`.fi` files); the vm reads no file system.
/// `external_headers` supplies the sibling `<Name>.fitsh` header texts
/// of the entry's inherit / library references (same layering).
pub fn compile_with_rv64im_at(
    file: &str,
    code: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    policy: &chain_policy::ChainPolicy,
) -> Ret<FitshCompileOutput> {
    let (output, _) = compile_with_rv64im_and_warnings_at(
        Some(file),
        code,
        external_rv64im,
        external_bodies,
        external_headers,
        policy,
    )?;
    Ok(output)
}

/// inspection mode (`fitshc fn`): like
/// [`compile_with_rv64im_and_warnings_at`] but with `ParseState::only_fn`
/// armed — only the named function's body is compiled; every other
/// `function` / `abstract` / rv64im declaration is skipped whole (their
/// signatures stay available to call-site checks through the pre-scan
/// tables), so a contract with errors elsewhere still compiles for
/// inspection. The third return element is the target's 1-based inclusive
/// declaration line range in `code` (None without spans).
pub fn compile_only_fn_at(
    file: &str,
    code: &str,
    only_fn: &str,
    external_rv64im: &[(&str, Vec<u8>)],
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    policy: &chain_policy::ChainPolicy,
) -> Ret<CompileAnnotateOut> {
    let mut state = prepare_only_fn(
        file,
        code,
        only_fn,
        external_bodies,
        external_headers,
        policy,
    )?;
    for (name, bytes) in external_rv64im {
        state
            .external_rv64im
            .insert((*name).to_string(), bytes.clone());
    }
    parse_top_level(&mut state, policy)?;
    Ok((
        (state.contract, state.source_maps, state.contract_name),
        state.warnings,
        state.only_fn_lines,
    ))
}

/// Source inspection returns the same release artifact used for disassembly
/// and, on request, the matching IRCode function body in canonical FitSH.
pub struct InspectedFunction {
    pub contract: Contract,
    pub lines: Option<(u32, u32)>,
    pub source_map: Option<SourceMap>,
    pub source_body: Option<String>,
}

/// Pass an indent unit to request FitSH. Size tables, IR and assembly views
/// skip formatting, and bytecode functions have no language view.
pub fn inspect_only_fn_at(
    file: &str,
    code: &str,
    only_fn: &str,
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    indent: Option<&str>,
    policy: &chain_policy::ChainPolicy,
) -> Ret<InspectedFunction> {
    let mut state = prepare_only_fn(
        file,
        code,
        only_fn,
        external_bodies,
        external_headers,
        policy,
    )?;
    state.only_fn_body_indent = indent.map(str::to_owned);
    parse_top_level(&mut state, policy)?;
    Ok(InspectedFunction {
        contract: state.contract,
        lines: state.only_fn_lines,
        source_map: state
            .source_maps
            .into_iter()
            .find(|(name, _)| name == only_fn)
            .map(|(_, map)| map),
        source_body: state.only_fn_source_body,
    })
}

fn prepare_only_fn(
    file: &str,
    code: &str,
    only_fn: &str,
    external_bodies: &[ExternalBody],
    external_headers: &[ExternalHeader],
    policy: &chain_policy::ChainPolicy,
) -> Ret<ParseState> {
    let tkr = Tokenizer::new(code.as_bytes(), policy.clone());
    let (tokens, spans) = tkr
        .parse_with_spans()
        .map_err(|e| sys::err(e.to_string()))?;
    // `fn` inspects the release artifact — strip debug statements,
    // blocks and debug-half functions from the token stream (and let the
    // .fi body splice strip with the same flavor) before parsing.
    let (tokens, spans, _) =
        super::debug_flavor::strip_for_flavor(tokens, spans, Flavor::Release, Some(file))
            .map_err(|e| sys::err(e.to_string()))?;
    let mut state = ParseState::with_spans(tokens, spans, Some(file.to_string()));
    state.flavor = Flavor::Release;
    for body in external_bodies {
        state
            .external_bodies
            .insert(body.name.clone(), body.clone());
    }
    state.header_tables = super::collect::build_header_tables(external_headers, policy)?;
    state.only_fn = Some(only_fn.to_string());
    // Inspection does not emit on-chain artifacts; placeholders are enough
    // so `inherit [P]` / `library [L]` compile without `[addr]`.
    state.sim_addrlist = true;
    Ok(state)
}

pub fn compile(code: &str, policy: &chain_policy::ChainPolicy) -> Ret<FitshCompileOutput> {
    let (output, _) = compile_with_warnings(code, policy)?;
    Ok(output)
}

// ---------------------------------------------------------------------------
// burn relocation table construction — the phase of
// the compile pipeline, split into the private `relocate` submodule. The
// `pub use` keeps the historical `fitshc::compiler::*` paths for the burn
// wiring (`compiler/src/fitshc/burn.rs`, the fitshc crate) and the wire tests.
// ---------------------------------------------------------------------------

mod relocate;

pub use relocate::{
    BurnRelocation, FuncBurnReport, SlotBurnReport, build_burn_relocation,
    build_lockscript_burn_plan,
};

/// Compile a release contract for an explicit ABI. This also checks host sites
/// introduced through raw bytecode and lowered IR before returning an artifact.
pub fn compile_for(
    code: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
    expected: vmwire::catalog::HostVersion,
) -> Ret<FitshCompileOutput> {
    hosts.require(expected)?;
    let (tokens, spans) = Tokenizer::new(code.as_bytes(), policy.clone()).parse_with_spans()?;
    let unit = CompilationUnit::prepare(
        None,
        LoadedCompile {
            tokens,
            spans,
            files: vec![],
            file_lines: vec![],
            only: None,
            header_checks_enabled: true,
        },
    )?
    .with_hosts(hosts);
    let output = compile_unit(
        unit,
        UnitInputs {
            file: None,
            code,
            external_rv64im: &[],
            external_bodies: &[],
            external_headers: &[],
            addr_overrides: &[],
            const_overrides: &[],
            mode: UnitMode::Contract,
            placeholder_missing_consts: false,
            assert_lines: false,
            require_as_assert: false,
            guard_level: crate::lang::syntax::GuardLevel::L2,
        },
        policy,
    )?
    .release;
    check_deployment(&output.0.clone().into_sto(), hosts, expected)?;
    Ok(output)
}

/// Build an unsigned kind-40 payload for a chain using the HVM deployment action.
/// The caller supplies storage pricing and nonce. Approval and admission remain
/// with the wallet and the target chain.
#[cfg(feature = "deploy-action")]
pub fn deploy_for(
    source: &str,
    policy: &chain_policy::ChainPolicy,
    hosts: vmwire::catalog::HostInterface,
    expected: vmwire::catalog::HostVersion,
    protocol_cost: field::Amount,
    nonce: u32,
    construct_argv: Vec<u8>,
) -> Ret<vmwire::contract::ContractDeploy> {
    let contract = compile_for(source, policy, hosts, expected)?.0.into_sto();
    Ok(vmwire::contract::ContractDeploy {
        protocol_cost,
        nonce: field::Uint4::from(nonce),
        construct_argv: field::BytesW2::from(construct_argv)?,
        marks: Default::default(),
        contract,
    })
}

/// Recheck the final, linked contract before publishing or signing a deployment.
pub fn check_deployment(
    contract: &vmwire::rt::ContractSto,
    hosts: vmwire::catalog::HostInterface,
    expected: vmwire::catalog::HostVersion,
) -> Ret<()> {
    use vmwire::rt::CodeType;
    hosts.require(expected)?;
    for code in contract
        .userfuncs
        .as_list()
        .iter()
        .map(|f| &f.code_stuff)
        .chain(contract.abstcalls.as_list().iter().map(|f| &f.code_stuff))
    {
        match code.parse_conf()?.code_type() {
            CodeType::Bytecode => hosts.check_bytecode(&code.data)?,
            CodeType::IRNode => {
                hosts.check_bytecode(&hvm_codegen::convert_ir_to_runtime_bytecode_with_entry(
                    &code.data,
                    vmwire::rt::verify::VerifyEntryStack::Argv,
                )?)?
            }
            CodeType::RV64IM => {} // RV64IM kernels have no Ext-A calls.
        }
    }
    Ok(())
}
