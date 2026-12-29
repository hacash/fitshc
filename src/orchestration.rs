use crate::vm;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use vm::calc::SpaceCap;
use vm::calc::container::CalcContainer;
use vm::fitshc::compiler::FitshCompileOutput;

use vm::fitshc::CalcRequest;
use vm::fitshc::compiler::{CompilationUnit, UnitInputs, compile_unit};
use vm::fitshc::debug_flavor::Flavor;

/// A build template selects one flavor. Burn and simulation need both.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Purpose {
    Contract,
    ContractTemplate,
    Test,
    Template,
}

#[derive(Debug, Copy, Clone)]
pub(crate) struct BuildPlan<'a> {
    cfg: &'a BuildConfig,
    purpose: Purpose,
    bindings: &'a [(String, field::Address)],
}
impl<'a> BuildPlan<'a> {
    pub(crate) fn contract(cfg: &'a BuildConfig) -> Self {
        Self {
            cfg,
            purpose: if cfg.placeholder_missing_consts {
                Purpose::ContractTemplate
            } else {
                Purpose::Contract
            },
            bindings: &[],
        }
    }
    pub(crate) fn simulation(
        cfg: &'a BuildConfig,
        bindings: &'a [(String, field::Address)],
    ) -> Self {
        Self {
            cfg,
            purpose: if cfg.placeholder_missing_consts {
                Purpose::Template
            } else {
                Purpose::Test
            },
            bindings,
        }
    }
    fn only(&self) -> Option<Flavor> {
        match self.purpose {
            Purpose::Contract | Purpose::ContractTemplate => Some(if self.cfg.debug_flavor {
                Flavor::Debug
            } else {
                Flavor::Release
            }),
            Purpose::Test | Purpose::Template => None,
        }
    }
}

use crate::resolve::{ElfDefaults, Resolution, resolve_requests};
use crate::rustbuild::KernelBuildRequest;

/// Options for a contract build.
#[derive(Debug, Clone)]
pub struct BuildConfig {
    /// `--calc name=path` overrides.
    pub overrides: BTreeMap<String, PathBuf>,
    /// `--body name=path` overrides (body files of bodyless
    /// `function`/`abstract` declarations; default: sibling `<name>.fi`).
    pub body_overrides: BTreeMap<String, PathBuf>,
    /// `--prefer-artifacts`: prefer prebuilt `.hcf1`/`.elf` artifacts over
    /// the sources (which stay the fallback when no artifact exists).
    pub prefer_artifacts: bool,
    /// Rebuild core/compiler_builtins for the C profiles too.
    pub strict: bool,
    /// Packing defaults for bare `.elf` inputs (profile, IO sizes, mem).
    pub elf_defaults: ElfDefaults,
    /// Cache root override for the shared kernel cache (`$FITSHC_CACHE` /
    /// `$XDG_CACHE_HOME/fitshc` / `~/.cache/fitshc` by default).
    pub cache_root: Option<PathBuf>,
    /// Never read or write the shared cache (release pipelines /
    /// `FITSHC_NO_CACHE=1`).
    pub no_cache: bool,
    /// Pre-probed toolchain versions for this command. Propagated into
    /// every rust kernel build so `rustc`/`cargo --version` run once.
    pub toolchain_versions: Option<(String, String)>,
    /// `[toolchain] rustc` from fitsh.toml: exact `major.minor.patch`. When
    /// set, kernel builds run under `RUSTUP_TOOLCHAIN=<version>` and the
    /// probed rustc must report exactly that version.
    pub rustc_pin: Option<String>,
    /// cross-contract call checks against sibling `<Name>.fitsh` header
    /// files of the entry's inherit / library references. Golden C2:
    /// default OFF — a wrong-name call builds and fails at RUNTIME with the
    /// deterministic CallNotExternal error; opt-in via `--header-check`.
    pub header_check: bool,
    /// Rewrite `assert`/`abort` to `require <source line>`. Default follows
    /// flavor (on in debug, off in release) unless the CLI overrides it.
    pub assert_lines: bool,
    /// runtime guard level ( — levels are policy).
    /// `--guard-level <0-3|L0-L3>`; compiler default L2 (boundary
    /// hardening). Recorded in build.json `flags.guard_level` and the test
    /// lock header ("a flag that changes `.code` bytes must be recorded").
    pub guard_level: vm::lang::syntax::GuardLevel,
    /// Size switch: compile `require <code>, cond` as `assert cond`.
    /// CLI `--require-as-assert` > fitsh.toml `[build] require_as_assert` > false.
    pub require_as_assert: bool,
    /// Emit / return the debug flavor artifact (`function debug` halves).
    pub debug_flavor: bool,
    /// inherit/library name → CONTRACT address (`[addr]`, `--addr`).
    pub addr_overrides: Vec<(String, field::Address)>,
    /// Const name → fixed-length scalar overrides (`[const]`, lockscript instantiation).
    pub const_overrides: Vec<(String, vm::fitshc::ConstOverride)>,
    /// TEMPLATE-compile switch. A value-less typed
    /// const bakes its burn placeholder face instead of failing on the
    /// missing override. Only the burn wiring's template passes arm this
    /// (with `const_overrides` empty); every user-facing entry keeps it off,
    /// so `fitshc build`'s "unbound value-less const is an error" behavior
    /// is unchanged. The test-track compile cache keys this flag — a
    /// template entry never serves a binding-carrying compile (the
    /// CompileKey template/instance split).
    pub placeholder_missing_consts: bool,
    /// fsr/c9d review D3: the build lane's TEMPLATE pass arms this together
    /// with `placeholder_missing_consts` — bare `library [<name>]` /
    /// `inherit [<name>]` compile against their deterministic placeholder
    /// addresses (the burn rewrites the slots from the binding chain), while
    /// the flavor selection, the kernel scan and the tests-only file law
    /// stay exactly the plain build's. Every other entry keeps it off: the
    /// strict build still fails an unresolvable name at compile time.
    pub sim_addrlist: bool,
    /// `[src] Name = path` — header / deploy lookup when the name is not the stem.
    pub src_map: BTreeMap<String, PathBuf>,
    /// `[header] paths` plus `--header-path`. Searched after `[src]`.
    pub header_paths: Vec<PathBuf>,
}

impl Default for BuildConfig {
    fn default() -> Self {
        BuildConfig {
            overrides: BTreeMap::new(),
            body_overrides: BTreeMap::new(),
            prefer_artifacts: false,
            strict: false,
            elf_defaults: ElfDefaults::default(),
            cache_root: None,
            no_cache: false,
            toolchain_versions: None,
            rustc_pin: None,
            header_check: false,
            assert_lines: false,
            guard_level: vm::lang::syntax::GuardLevel::L2,
            require_as_assert: false,
            debug_flavor: false,
            addr_overrides: Vec::new(),
            const_overrides: Vec::new(),
            placeholder_missing_consts: false,
            sim_addrlist: false,
            src_map: BTreeMap::new(),
            header_paths: Vec::new(),
        }
    }
}

/// What was built/fetched for one kernel.
#[derive(Debug, Clone)]
pub struct KernelArtifact {
    pub name: String,
    pub origin: &'static str,
    /// Path of the source of truth (`.rs`, `.hcf1` or `.elf`), when on disk.
    pub source: Option<PathBuf>,
    pub profile_byte: u8,
    pub input_max: u16,
    pub output_max: u16,
    pub mem_kib: u32,
    pub image_len: usize,
    pub code_len: usize,
    pub rodata_len: usize,
    pub init_len: usize,
    pub image_id: String,
    pub cache_hit: bool,
    /// the `--version` lines this kernel was built under
    /// (rust-source kernels only; `None` for prebuilt / fitsh bodies).
    pub rustc_version: Option<String>,
    pub cargo_version: Option<String>,
    /// the recipe label recorded in `<unit>.build.json` (profile name,
    /// e.g. "rv64im"); rust-source kernels only.
    pub recipe: Option<String>,
    /// Container bytes as injected into the contract.
    pub container_bytes: Vec<u8>,
    /// Cache/build directory (rust-source kernels only; retained shared
    /// cache entry when present).
    pub build_dir: Option<PathBuf>,
    /// Transitive source deps from rustc dep-info (rust-source kernels).
    pub deps: Vec<(PathBuf, String)>,
}

/// resolve the contract's bodyless `function`/`abstract` declarations to
/// body-file texts. Lookup order: a `--body name=path` override, then the
/// sibling `<name>.fi` of the `.fitsh` file. A missing body file is an error
/// listing the searched paths and the declaration the file must carry. This
/// is the only place body files are read — the vm receives plain texts.
///
/// Returns the texts (fed to `compile_with_rv64im_at` as `external_bodies`)
/// and, per declaration, `(name, is_abstract, source_file)` for contractmap
/// bookkeeping. Every caller holds the token stream (the compile reuses it
/// for the kernel scan), so the token entry is the only one.
pub fn resolve_body_files_tokens(
    source: &str,
    tokens: &[vm::Token],
    spans: &[vm::lang::TokenSpan],
    fitsh_path: &Path,
    overrides: &BTreeMap<String, PathBuf>,
    policy: &chain_policy::ChainPolicy,
) -> BodyFilesResolved {
    let decls = if tokens.is_empty() {
        vm::fitshc::collect_bodyless_functions(source, policy).map_err(|e| e.to_string())?
    } else {
        vm::fitshc::collect_bodyless_functions_tokens(tokens, spans).map_err(|e| e.to_string())?
    };
    resolve_body_declarations(decls, fitsh_path, overrides)
}

fn resolve_body_declarations(
    decls: Vec<vm::fitshc::BodylessFunc>,
    fitsh_path: &Path,
    overrides: &BTreeMap<String, PathBuf>,
) -> BodyFilesResolved {
    let dir = fitsh_path.parent().unwrap_or(Path::new("."));
    let mut bodies = Vec::new();
    let mut sources = Vec::new();
    for decl in decls {
        let kind = if decl.is_abstract {
            "abstract"
        } else {
            "function"
        };
        let path = if let Some(p) = overrides.get(&decl.name) {
            if !p.is_file() {
                return Err(format!("--body override {} does not exist", p.display()));
            }
            p.clone()
        } else {
            let cand = dir.join(format!("{}.fi", decl.name));
            if !cand.is_file() {
                let decl_text = vm::fitshc::render_sig_tokens(&decl.sig_tokens);
                return Err(format!(
                    "no body file found for {kind} '{}'\n  searched:\n    {}\n  \
                     write a file holding exactly one definition:\n    {decl_text} {{ ... }}\n  \
                     or pass --body {}=<path>",
                    decl.name,
                    cand.display(),
                    decl.name
                ));
            }
            cand
        };
        let text =
            std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        bodies.push(vm::fitshc::ExternalBody {
            name: decl.name.clone(),
            file: path.display().to_string(),
            text,
        });
        sources.push((
            decl.name.clone(),
            decl.is_abstract,
            path.display().to_string(),
        ));
    }
    Ok((bodies, sources))
}

/// load the sibling `<Name>.fitsh` header files of the entry's inherit /
/// library references. A reference without such a file is simply skipped
/// (that parent/library contributes no signatures and its call sites are not
/// name-checked — compiling proceeds as before); a file that exists is read
/// as plain text and handed to the vm, which scans signatures only. This is
/// the only place header files are read.
pub fn resolve_header_files(
    source: &str,
    fitsh_path: &Path,
    src_map: &BTreeMap<String, PathBuf>,
    header_paths: &[PathBuf],
    policy: &chain_policy::ChainPolicy,
) -> Result<Vec<vm::fitshc::ExternalHeader>, String> {
    resolve_header_refs(
        vm::fitshc::collect_contract_refs(source, policy).map_err(|e| e.to_string())?,
        fitsh_path,
        src_map,
        header_paths,
    )
}
fn resolve_header_refs(
    (inherits, libs): (Vec<String>, Vec<String>),
    fitsh_path: &Path,
    src_map: &BTreeMap<String, PathBuf>,
    header_paths: &[PathBuf],
) -> Result<Vec<vm::fitshc::ExternalHeader>, String> {
    let dir = fitsh_path.parent().unwrap_or(Path::new("."));
    let mut headers = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for name in inherits.iter().chain(libs.iter()) {
        if !seen.insert(name.clone()) {
            continue;
        }
        let cand = header_candidate(name, dir, src_map, header_paths)?;
        let Some(cand) = cand else {
            continue;
        };
        let text =
            std::fs::read_to_string(&cand).map_err(|e| format!("read {}: {e}", cand.display()))?;
        headers.push(vm::fitshc::ExternalHeader {
            name: name.clone(),
            file: cand.display().to_string(),
            text,
        });
    }
    Ok(headers)
}

/// `[src]` is exact. A missing explicit path fails. Otherwise the first
/// `<header path>/<Name>.fitsh` wins, then the entry directory.
fn header_candidate(
    name: &str,
    entry_dir: &Path,
    src_map: &BTreeMap<String, PathBuf>,
    header_paths: &[PathBuf],
) -> Result<Option<PathBuf>, String> {
    if let Some(explicit) = src_map.get(name) {
        if !explicit.is_file() {
            return Err(format!(
                "[src] {name} = {} is not a file",
                explicit.display()
            ));
        }
        return Ok(Some(explicit.clone()));
    }
    for dir in header_paths {
        let cand = dir.join(format!("{name}.fitsh"));
        if cand.is_file() {
            return Ok(Some(cand));
        }
    }
    let sibling = entry_dir.join(format!("{name}.fitsh"));
    if sibling.is_file() {
        return Ok(Some(sibling));
    }
    Ok(None)
}

/// Compile a `.fitsh` source, resolving every `function rv64im <name>(...)`
/// declaration without an inline payload to container bytes first, and every
/// bodyless `function`/`abstract` declaration to its `.fi` body text.
/// The final compile re-runs the full parser, so signature and duplicate
/// checks stay exactly where they are today.
///
/// The fourth return element maps each source-map entry (`foo` /
/// `abstract::foo`) to the file its body came from (inline bodies point at
/// the entry `.fitsh`), for the contractmap.
/// Full compile result of `compile_fitsh_with_calcs` (output + artifacts +
/// warnings + per-entry source maps + top-level tests), aliased for
/// readability; the type is unchanged.
pub type FitshCompileAllResult = Result<
    (
        FitshCompileOutput,
        Vec<KernelArtifact>,
        Vec<String>,
        Vec<(String, String)>,
        vm::fitshc::TopLevelTests,
    ),
    String,
>;

/// Internal builds always own their flavor results. Only the external
/// compatibility wrapper projects the optional second tuple element.
pub(crate) struct BuildOutput {
    pub flavors: vm::fitshc::FlavorCompile,
    pub artifacts: Vec<KernelArtifact>,
    pub warnings: Vec<String>,
    pub func_sources: Vec<(String, String)>,
}

/// External-body scan result of [`resolve_body_files_tokens`].
pub type BodyFilesResolved =
    Result<(Vec<vm::fitshc::ExternalBody>, Vec<(String, bool, String)>), String>;

/// The [`KernelArtifact`] of an already-decoded container (prebuilt `.hcf1`,
/// packed `.elf`, or a lowered fitsh kernel body): never a cache hit, no
/// toolchain provenance, no build dir.
fn decoded_artifact(
    name: &str,
    origin: &'static str,
    source: PathBuf,
    c: &CalcContainer,
    container_bytes: Vec<u8>,
) -> KernelArtifact {
    KernelArtifact {
        name: name.to_string(),
        origin,
        source: Some(source),
        profile_byte: c.profile,
        input_max: c.input_max,
        output_max: c.output_max,
        mem_kib: c.mem_kib,
        image_len: container_bytes.len(),
        code_len: c.exec_filesz(),
        rodata_len: c.ro_filesz(),
        init_len: c.rw_filesz(),
        image_id: hex::encode(c.image_id()),
        cache_hit: false,
        rustc_version: None,
        cargo_version: None,
        recipe: None,
        container_bytes,
        build_dir: None,
        deps: Vec::new(),
    }
}

pub fn compile_fitsh_with_calcs(
    source: &str,
    fitsh_path: &Path,
    cfg: &BuildConfig,
    policy: &chain_policy::ChainPolicy,
) -> FitshCompileAllResult {
    let BuildOutput {
        flavors,
        artifacts,
        warnings,
        func_sources,
    } = compile_fitsh_calcs_inner(
        source,
        fitsh_path,
        BuildPlan::contract(cfg),
        &BuildSession::default(),
        policy,
    )?;
    let (out, tests) = if cfg.debug_flavor {
        (flavors.debug, flavors.tests_debug)
    } else {
        (flavors.release, flavors.tests_release)
    };
    Ok((out, artifacts, warnings, func_sources, tests))
}

/// [`compile_fitsh_with_calcs`] plus the flavor
/// compile itself — the burn relocation sources ride
/// `fc.burn_sources_debug` / `fc.burn_sources_release`, so the caller can
/// build the relocation table for the exact artifact it ships
/// (`vm::fitshc::compiler::build_burn_relocation` on the same pass's
/// `ContractSto`). The five leading tuple elements are identical to
/// [`compile_fitsh_with_calcs`].
pub fn compile_fitsh_with_calcs_flavor(
    source: &str,
    fitsh_path: &Path,
    cfg: &BuildConfig,
    policy: &chain_policy::ChainPolicy,
) -> Result<
    (
        (
            FitshCompileOutput,
            Vec<KernelArtifact>,
            Vec<String>,
            Vec<(String, String)>,
            vm::fitshc::TopLevelTests,
        ),
        Option<vm::fitshc::FlavorCompile>,
    ),
    String,
> {
    BuildSession::default().compile(source, fitsh_path, cfg, policy)
}

impl BuildSession {
    pub fn compile(
        &self,
        source: &str,
        fitsh_path: &Path,
        cfg: &BuildConfig,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<
        (
            (
                FitshCompileOutput,
                Vec<KernelArtifact>,
                Vec<String>,
                Vec<(String, String)>,
                vm::fitshc::TopLevelTests,
            ),
            Option<vm::fitshc::FlavorCompile>,
        ),
        String,
    > {
        let BuildOutput {
            flavors,
            artifacts,
            warnings,
            func_sources,
        } = compile_fitsh_calcs_inner(source, fitsh_path, BuildPlan::contract(cfg), self, policy)?;
        let (out, tests) = if cfg.debug_flavor {
            (&flavors.debug, &flavors.tests_debug)
        } else {
            (&flavors.release, &flavors.tests_release)
        };
        Ok((
            (
                out.clone(),
                artifacts,
                warnings,
                func_sources,
                tests.clone(),
            ),
            Some(flavors),
        ))
    }
}

/// tests-mode compile: same kernel resolution, but the final pass runs
/// through the flavor entry — tests-only files are allowed, `library [<name>]`
/// / `inherit [<name>]` without addresses compile against `addr_overrides`
/// (unique placeholders for the rest), and both artifacts (debug + release)
/// plus the top-level test material come back for the runner.
pub struct TestsCompile {
    /// The official artifact (debug code stripped).
    pub release: FitshCompileOutput,
    /// Pass-1 artifact: every debug statement / block / debug-half function
    /// present (`fitshc test --debug` runs this one).
    pub debug: FitshCompileOutput,
    /// Top-level test material of the debug pass (sections, includes, consts).
    pub tests_debug: vm::fitshc::TopLevelTests,
    /// Top-level test material of the release pass (same sections; the
    /// `contracts` are the stripped artifacts).
    pub tests_release: vm::fitshc::TopLevelTests,
    /// `(contract, function)` halves that exist only in the debug artifact:
    /// tests calling one are debug-only (skipped + annotated in the default
    /// mode, executed under `--debug`).
    pub debug_only_funcs: Vec<(String, String)>,
    pub artifacts: Vec<KernelArtifact>,
    pub warnings: Vec<String>,
    /// relocation sources of BOTH flavor passes —
    /// the burn wiring builds the table for the exact artifact it ships
    /// (the same flavor pick as `debug` / `release`), through
    /// `vm::fitshc::compiler::build_burn_relocation` /
    /// `build_lockscript_burn_plan`.
    pub burn_debug: vm::fitshc::state::BurnSources,
    pub burn_release: vm::fitshc::state::BurnSources,
}

pub fn compile_fitsh_tests_with_calcs(
    source: &str,
    fitsh_path: &Path,
    cfg: &BuildConfig,
    addr_overrides: &[(String, field::Address)],
    policy: &chain_policy::ChainPolicy,
) -> Result<TestsCompile, String> {
    compile_simulation(
        source,
        fitsh_path,
        BuildPlan::simulation(cfg, addr_overrides),
        policy,
    )
}

/// Compile both template faces without manufacturing a test address list.
pub fn compile_template(
    source: &str,
    path: &Path,
    cfg: &BuildConfig,
    policy: &chain_policy::ChainPolicy,
) -> Result<TestsCompile, String> {
    compile_simulation(
        source,
        path,
        BuildPlan {
            cfg,
            purpose: Purpose::Template,
            bindings: &[],
        },
        policy,
    )
}

fn compile_simulation(
    source: &str,
    fitsh_path: &Path,
    plan: BuildPlan<'_>,
    policy: &chain_policy::ChainPolicy,
) -> Result<TestsCompile, String> {
    let BuildOutput {
        flavors: fc,
        artifacts,
        warnings,
        ..
    } = compile_fitsh_calcs_inner(source, fitsh_path, plan, &BuildSession::default(), policy)?;
    Ok(TestsCompile {
        debug: fc.debug,
        tests_debug: fc.tests_debug,
        tests_release: fc.tests_release,
        debug_only_funcs: fc.info.debug_only_funcs,
        release: fc.release,
        artifacts,
        warnings,
        burn_debug: fc.burn_sources_debug,
        burn_release: fc.burn_sources_release,
    })
}

/// Reuse stays inside one command, even when the caller reuses a BuildConfig.
#[derive(Default)]
pub struct BuildSession {
    kernels: std::sync::Mutex<BTreeMap<(PathBuf, String), KernelArtifact>>,
}

fn build_rs_kernel(
    session: &BuildSession,
    name: &str,
    origin: &'static str,
    path: PathBuf,
    meta: &crate::meta::KernelMeta,
    has_input: bool,
    cfg: &BuildConfig,
    cap: &SpaceCap,
) -> Result<(KernelArtifact, Vec<u8>), String> {
    let req = KernelBuildRequest {
        name,
        source_path: &path,
        meta,
        has_input,
        cap,
        strict: cfg.strict,
        cache_root: cfg.cache_root.clone(),
        no_cache: cfg.no_cache,
        rustc_pin: cfg.rustc_pin.clone(),
        versions: cfg.toolchain_versions.clone(),
    };
    let spec = req.prepare()?;
    let identity = (spec.source.clone(), spec.key.clone());
    if let Ok(guard) = session.kernels.lock() {
        if let Some(hit) = guard.get(&identity) {
            let mut artifact = hit.clone();
            artifact.origin = origin;
            let bytes = artifact.container_bytes.clone();
            return Ok((artifact, bytes));
        }
    }
    let built = req.build_prepared(spec)?;
    let artifact = KernelArtifact {
        name: name.to_string(),
        origin,
        source: Some(path),
        profile_byte: built.container.profile,
        input_max: built.container.input_max,
        output_max: built.container.output_max,
        mem_kib: built.container.mem_kib,
        image_len: built.container_bytes.len(),
        code_len: built.container.exec_filesz(),
        rodata_len: built.container.ro_filesz(),
        init_len: built.container.rw_filesz(),
        image_id: hex::encode(built.container.image_id()),
        cache_hit: built.cache_hit,
        rustc_version: Some(built.versions.0.clone()),
        cargo_version: Some(built.versions.1.clone()),
        recipe: Some(meta.profile.as_str().to_string()),
        container_bytes: built.container_bytes.clone(),
        build_dir: built.build_dir_retained.then_some(built.build_dir),
        deps: built.deps,
    };
    if let Ok(mut guard) = session.kernels.lock() {
        guard.entry(identity).or_insert_with(|| artifact.clone());
    }
    Ok((artifact, built.container_bytes))
}

/// Lower one native fitsh kernel body to container bytes — the ONE
/// `compile_rv64im_body_kernel_at` call shape (no extra closures or
/// headers, the fitsh file as the source label), shared by the resolution
/// loop and [`single_body_kernel`].
fn lower_fitsh_body_kernel(
    name: &str,
    req: &CalcRequest,
    meta: &vm::fitshc::Rv64imBodyMeta,
    cap: &SpaceCap,
    fitsh_display: &str,
    kernel_structs: &vm::fitshc::compile_body::StructEnv,
    policy: &chain_policy::ChainPolicy,
) -> Result<Vec<u8>, String> {
    vm::fitshc::compile_rv64im_body_kernel_at(
        name,
        req.body.clone().unwrap_or_default(),
        &req.body_spans,
        req.arg_name.as_deref(),
        &[],
        &[],
        &[],
        meta,
        cap,
        Some(fitsh_display),
        kernel_structs,
        policy,
    )
    .map_err(|e| e.to_string())
}

/// The final pass's bound-address table: `cfg.addr_overrides` plus, in
/// tests mode, the caller's placeholder table (a later entry wins).
fn merged_addr_bindings(
    cfg: &BuildConfig,
    addr_overrides: &[(String, field::Address)],
) -> Vec<(String, field::Address)> {
    let mut bound: BTreeMap<String, field::Address> = cfg.addr_overrides.iter().cloned().collect();
    {
        for (n, a) in addr_overrides {
            bound.insert(n.clone(), *a);
        }
    }
    bound.into_iter().collect()
}

/// per-function source files for the contractmap — body-file functions
/// point at their `.fi`, includes at `include::<path>`, inline ones at the
/// entry `.fitsh`.
fn contractmap_sources(
    body_sources: Vec<(String, bool, String)>,
    output: &FitshCompileOutput,
    fitsh_display: &str,
) -> Vec<(String, String)> {
    let mut func_sources: Vec<(String, String)> = body_sources
        .into_iter()
        .map(|(name, is_abstract, path)| {
            (
                if is_abstract {
                    format!("abstract::{name}")
                } else {
                    name
                },
                path,
            )
        })
        .collect();
    for (key, _) in &output.1 {
        if !func_sources.iter().any(|(k, _)| k == key) {
            func_sources.push((key.clone(), fitsh_display.to_string()));
        }
    }
    func_sources
}

/// Plan selection is independent of the number of supplied bindings.
pub(crate) fn compile_fitsh_calcs_inner(
    source: &str,
    fitsh_path: &Path,
    plan: BuildPlan<'_>,
    session: &BuildSession,
    policy: &chain_policy::ChainPolicy,
) -> Result<BuildOutput, String> {
    let cfg = plan.cfg;
    let cap = &format_space_cap();
    let loaded = crate::include::load_source(fitsh_path, source, policy)?;
    let include_paths = loaded.includes;
    let source = loaded.text.as_str();
    let file = fitsh_path.display().to_string();
    let header_refs = cfg
        .header_check
        .then(|| vm::fitshc::collect::scan_contract_refs(&loaded.tokens));
    let unit = CompilationUnit::prepare(
        Some(&file),
        vm::fitshc::LoadedCompile {
            files: loaded.files,
            file_lines: loaded.file_lines,
            tokens: loaded.tokens,
            spans: loaded.spans,
            only: plan.only(),
            header_checks_enabled: cfg.header_check,
        },
    )
    .map_err(|e| e.to_string())?;
    let (external_bodies, mut body_sources) = resolve_body_declarations(
        unit.bodyless_functions().map_err(|e| e.to_string())?,
        fitsh_path,
        &cfg.body_overrides,
    )?;
    for p in &include_paths {
        body_sources.push((
            format!("include::{}", p.display()),
            false,
            p.display().to_string(),
        ));
    }
    // header files of the inherit / library references (loaded only when
    // the opt-in `--header-check` / `header_check` is set — golden C2
    // default OFF).
    let external_headers = if let Some(refs) = header_refs {
        resolve_header_refs(refs, fitsh_path, &cfg.src_map, &cfg.header_paths)?
    } else {
        Vec::new()
    };
    let requests: Vec<CalcRequest> = unit.calc_requests().map_err(|e| e.to_string())?;
    let resolutions =
        resolve_requests(fitsh_path, &requests, &cfg.overrides, cfg.prefer_artifacts)?;

    let mut pairs: Vec<(String, Vec<u8>)> = Vec::new();
    let mut artifacts = Vec::new();
    let mut warnings = Vec::new();
    // Non-rust resolutions stay sequential; rust sources fan out.
    let mut rust_jobs: Vec<(
        usize,
        String,
        PathBuf,
        crate::meta::KernelMeta,
        bool,
        &'static str,
    )> = Vec::new();
    let mut slots: Vec<Option<(KernelArtifact, Vec<u8>)>> = Vec::with_capacity(resolutions.len());
    for (name, res) in resolutions {
        let origin = res.origin();
        match res {
            Resolution::Rs {
                path,
                meta,
                has_input,
            } => {
                let idx = slots.len();
                slots.push(None);
                rust_jobs.push((idx, name, path, meta, has_input, origin));
            }
            Resolution::Container(path) => {
                let (c, bytes) = crate::resolve::load_container_file(&path, cap)?;
                slots.push(Some((
                    decoded_artifact(&name, origin, path, &c, bytes.clone()),
                    bytes,
                )));
            }
            Resolution::Elf(path) => {
                let (c, bytes) = crate::resolve::pack_elf_file(&path, &cfg.elf_defaults, cap)?;
                slots.push(Some((
                    decoded_artifact(&name, origin, path, &c, bytes.clone()),
                    bytes,
                )));
            }
            Resolution::FitshBody { req } => {
                let meta = crate::meta::fitsh_body_meta(fitsh_path, source, &req.name)?;
                let kernel_structs = unit
                    .kernel_env(&req.name, cfg.guard_level)
                    .map_err(|e| e.to_string())?;
                let bytes = lower_fitsh_body_kernel(
                    &req.name,
                    &req,
                    &meta,
                    cap,
                    &fitsh_path.display().to_string(),
                    &kernel_structs,
                    policy,
                )?;
                let c = vm::fitshc::kernel::decode_container(&bytes).map_err(|e| e.to_string())?;
                slots.push(Some((
                    decoded_artifact(&name, origin, fitsh_path.to_path_buf(), &c, bytes.clone()),
                    bytes,
                )));
            }
        }
    }
    if rust_jobs.len() <= 1 {
        for (idx, name, path, meta, has_input, origin) in rust_jobs {
            let (artifact, bytes) =
                build_rs_kernel(session, &name, origin, path, &meta, has_input, cfg, cap)?;
            slots[idx] = Some((artifact, bytes));
        }
    } else {
        use std::sync::Mutex;
        let first_err: Mutex<Option<String>> = Mutex::new(None);
        let slot_results: Mutex<Vec<(usize, KernelArtifact, Vec<u8>)>> = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for (idx, name, path, meta, has_input, origin) in &rust_jobs {
                scope.spawn(|| {
                    if first_err.lock().ok().and_then(|g| g.clone()).is_some() {
                        return;
                    }
                    match build_rs_kernel(
                        session,
                        name,
                        *origin,
                        path.clone(),
                        meta,
                        *has_input,
                        cfg,
                        cap,
                    ) {
                        Ok((artifact, bytes)) => {
                            if let Ok(mut g) = slot_results.lock() {
                                g.push((*idx, artifact, bytes));
                            }
                        }
                        Err(e) => {
                            if let Ok(mut g) = first_err.lock() {
                                if g.is_none() {
                                    *g = Some(e);
                                }
                            }
                        }
                    }
                });
            }
        });
        if let Some(e) = first_err.into_inner().ok().and_then(|x| x) {
            return Err(e);
        }
        for (idx, artifact, bytes) in slot_results.into_inner().unwrap_or_default() {
            slots[idx] = Some((artifact, bytes));
        }
    }
    for slot in slots {
        let (artifact, bytes) = slot.expect("resolution slot filled");
        let name = artifact.name.clone();
        artifacts.push(artifact);
        pairs.push((name, bytes));
    }

    let inject: Vec<(&str, Vec<u8>)> = pairs.iter().map(|(n, b)| (n.as_str(), b.clone())).collect();
    let bound = merged_addr_bindings(cfg, plan.bindings);
    let tests_mode = matches!(plan.purpose, Purpose::Test | Purpose::Template);
    let fc = compile_unit(
        unit,
        UnitInputs {
            file: Some(&file),
            code: source,
            external_rv64im: &inject,
            external_bodies: &external_bodies,
            external_headers: &external_headers,
            mode: vm::fitshc::compiler::UnitMode::select(tests_mode, cfg.sim_addrlist),
            addr_overrides: &bound,
            assert_lines: cfg.assert_lines,
            guard_level: cfg.guard_level,
            require_as_assert: cfg.require_as_assert,
            const_overrides: &cfg.const_overrides,
            placeholder_missing_consts: matches!(
                plan.purpose,
                Purpose::Template | Purpose::ContractTemplate
            ),
        },
        policy,
    )
    .map_err(|e| e.to_string())?;
    warnings.extend(fc.warnings.iter().cloned());
    let func_sources = match plan.only() {
        Some(flavor) => contractmap_sources(
            body_sources,
            if matches!(flavor, Flavor::Debug) {
                &fc.debug
            } else {
                &fc.release
            },
            &file,
        ),
        None => Vec::new(),
    };
    Ok(BuildOutput {
        flavors: fc,
        artifacts,
        warnings,
        func_sources,
    })
}

/// Format ceiling for packing a container: the container format's own
/// maximum, not a chain's `SpaceCap`. Delegates to the single source in
/// `vm::fitshc::kernel`.
pub fn format_space_cap() -> SpaceCap {
    vm::fitshc::kernel::format_space_cap()
}

/// Compile the single native fitsh kernel body of a contract (`run` /
/// `image` on a `.fitsh` file). Errors name the candidates when the
/// contract carries zero or several body kernels, or forwards the lowering
/// error otherwise.
pub fn single_body_kernel(
    fitsh_path: &Path,
    source: &str,
    cap: &SpaceCap,
    guard_level: vm::lang::syntax::GuardLevel,
    policy: &chain_policy::ChainPolicy,
) -> Result<(String, Vec<u8>), String> {
    let (kernel_tokens, spans) = vm::lang::Tokenizer::new(source.as_bytes(), policy.clone())
        .parse_with_spans()
        .map_err(|e| e.to_string())?;
    let requests = vm::fitshc::collect_calc_requests_tokens(&kernel_tokens, &spans)
        .map_err(|e| e.to_string())?;
    let bodies: Vec<_> = requests.iter().filter(|r| r.body.is_some()).collect();
    match bodies.len() {
        1 => {}
        0 => {
            return Err(format!(
                "{}: no native fitsh kernel body (function rv64im f(...) {{ ... }}) found",
                fitsh_path.display()
            ));
        }
        n => {
            let names: Vec<String> = bodies.iter().map(|r| r.name.clone()).collect();
            return Err(format!(
                "{}: {n} fitsh kernel bodies ({}) but this command runs one; \
                 split the contract or use `fitshc build`",
                fitsh_path.display(),
                names.join(", ")
            ));
        }
    }
    let req = bodies[0];
    let meta = crate::meta::fitsh_body_meta(fitsh_path, source, &req.name)?;
    let kernel_structs =
        vm::fitshc::parse_top::kernel_struct_env_for_kernel(&kernel_tokens, &req.name, guard_level)
            .map_err(|e| e.to_string())?;
    let bytes = lower_fitsh_body_kernel(
        &req.name,
        req,
        &meta,
        cap,
        &fitsh_path.display().to_string(),
        &kernel_structs,
        policy,
    )?;
    Ok((req.name.clone(), bytes))
}

/// Execute a resolved container locally (the `fitshc run` smoke test):
/// interpreter+AOT exactly like a node would.
#[cfg(feature = "simulation")]
pub fn run_container(
    container: CalcContainer,
    input: &[u8],
    cycles: u64,
) -> Result<(Vec<u8>, u64, u64), String> {
    let cap = format_space_cap();
    let obj = vm::calc::CalcFnObj::build(container, &cap, vm::calc::CalcHostConfig::new())
        .map_err(|e| format!("verify/build kernel: {e}"))?;
    let limits = vm::calc::CalcRunLimits {
        cycles,
        resource: i64::MAX,
        deadline: None,
    };
    let exec = obj.run(input, limits);
    match exec.result {
        Ok(out) => Ok((out, exec.cycles_used, exec.resource.max(0) as u64)),
        Err(e) => Err(format!(
            "kernel run failed: {} (cycles used: {})",
            describe_run_abort(&e, exec.exit_code),
            exec.cycles_used
        )),
    }
}

/// Decode a calc run abort for the CLI failure surface.
///
/// Architectural aborts travel as a guest HALT with a nonzero exit code
/// (`vm/src/calc/interp.rs` GuestExit → `CalcExec { result: Err(Trap),
/// exit_code }`), so the exit code — not the coarse `CalcAbortKind::Trap`
/// classification — carries the meaning: 90 = arithmetic fault, 71 = cast
/// failure (guest exit ABI, independent of VM error codes). Everything
/// else maps to a plain-language cause.
#[cfg(feature = "simulation")]
pub fn describe_run_abort(abort: &vm::calc::CalcAbortKind, exit_code: u64) -> String {
    use vm::ir::rv64::{EXIT_ARITH, EXIT_CAST};
    match abort {
        vm::calc::CalcAbortKind::Trap => {
            if exit_code == EXIT_ARITH {
                "kernel aborted: arithmetic fault (exit code 90) — checked overflow \
                 or division fault"
                    .to_string()
            } else if exit_code == EXIT_CAST {
                "kernel aborted: cast failure (exit code 71) — a runtime `as` cast \
                 was out of range"
                    .to_string()
            } else if exit_code != 0 {
                format!("kernel exited with code {exit_code} (guest halt)")
            } else {
                "kernel aborted: machine trap (no exit code reported)".to_string()
            }
        }
        vm::calc::CalcAbortKind::OutOfGas => {
            "kernel aborted: out of gas (cycle budget exhausted)".to_string()
        }
        vm::calc::CalcAbortKind::Deadline => {
            "kernel aborted: wall-clock deadline elapsed".to_string()
        }
        vm::calc::CalcAbortKind::OutOfResource => {
            "kernel aborted: resource budget cannot cover the minimum charge".to_string()
        }
        vm::calc::CalcAbortKind::EngineMismatch => {
            "kernel aborted: interpreter/AOT engine mismatch (fatal, not guest-visible)".to_string()
        }
    }
}
