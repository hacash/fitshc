//! `fitshc build`: compile one unit (or `--all` pack entries) and write the
//! artifacts.
//!
//! Artifact layout — everything lands under the flavored artifact root
//! `<target>/<flavor>/` (`--target` wins, then fitsh.toml `[build] target`,
//! then `<fitsh.toml dir>/target`; flavor = `debug`|`release`):
//!
//! ```text
//! <unit>.code               encoded ContractSto (contract units; a
//!                           binding-carrying build ships the BURNED face)
//! <unit>.contractmap.json   per-function source maps + provenance paths
//! <unit>.build.json         reproducibility manifest (sources, kernels,
//!                           flags, burn relocation/record faces)
//! <kernel>.hcf1             one container per calc kernel of the unit
//! <unit>.lockscript         encoded lockscript (lockscript units)
//! <unit>.lockscript.json    manifest, archived as <address>.lockscript.json
//! ```
//!
//! Every write stages through `publish::Publish` and commits once per
//! command (a compile failure leaves the artifact dirs untouched).

use super::*;
use field::*;
use fitshc::vm::contract::ContractSto;
use serde_json::{Value, json};
use std::fs;

/// A `compile_fitsh_with_calcs_flavor` output — the shape both the template
/// pass and the plain pass return (the shipped pass, whichever it is).
type ShippedPass = (
    (
        fitshc::vm::fitshc::compiler::FitshCompileOutput,
        Vec<fitshc::KernelArtifact>,
        Vec<String>,
        Vec<(String, String)>,
        fitshc::vm::fitshc::TopLevelTests,
    ),
    Option<fitshc::vm::fitshc::FlavorCompile>,
);

/// The burn-law outcome of the template pass for one binding-carrying unit
/// a burned artifact (contract sto or compiled lockscript),
/// its build.json face (the relocation table / the lockscript plan), the
/// burn record and the template pass itself (a burned build ships THIS
/// pass — the artifact is the burned template).
struct BurnFace {
    burned: Option<ContractSto>,
    burned_script: Option<fitshc::vm::fitshc::CompiledLockscript>,
    burn_plan_json: Option<Value>,
    burn_rel_json: Option<Value>,
    burn_record: Option<fitshc::burn_wire::BurnRecord>,
    template_compile: Option<ShippedPass>,
}

impl BurnFace {
    /// Nothing burned: every field falls through to the plain compile.
    fn empty() -> BurnFace {
        BurnFace {
            burned: None,
            burned_script: None,
            burn_plan_json: None,
            burn_rel_json: None,
            burn_record: None,
            template_compile: None,
        }
    }
}

/// The outcome of the ONE burn law applied over a unit's slots (the build
/// lane): burned (the caller ships the template pass) or the D5 recompile
/// fallback (the caller serves the plain compile; `record` already carries
/// the resolved face). An invalid binding is a hard error.
enum TemplateBurn<T> {
    Burned {
        artifact: T,
        record: Option<fitshc::burn_wire::BurnRecord>,
        face_json: Value,
    },
    Recompile {
        record: fitshc::burn_wire::BurnRecord,
    },
}

/// A value-less const no binding covers (the unbound-placeholder gate of
/// task 12's build law).
fn has_unbound_placeholder(
    bs: &fitshc::vm::fitshc::state::BurnSources,
    chain: &[(String, fitshc::vm::fitshc::ConstOverride)],
) -> bool {
    bs.placeholder_consts
        .iter()
        .any(|n| !chain.iter().any(|(bn, _)| bn == n))
}

/// The ONE burn law of the template pass, shared by the contract and
/// lockscript arms (they were copy-paste twins): the unified
/// unbound-address-slot refusal (fsr/c9d D3(c)), the unmatched-binding
/// warnings, then the burn application with the D5
/// `--require-burn` fallback refusal and warning. Every text byte-pinned.
#[allow(clippy::too_many_arguments)]
fn apply_template_burn<'a, T>(
    unit_label: &str,
    require_burn: bool,
    chain: &[(String, fitshc::vm::fitshc::ConstOverride)],
    chain_addrs: &[(String, field::Address)],
    value_slot_names: Vec<String>,
    addr_slot_names: Vec<String>,
    template_slots: impl Iterator<Item = (&'a str, bool)>,
    face_json: Value,
    burn: impl FnOnce(&mut std::collections::BTreeSet<String>) -> fitshc::burn_wire::BurnOutcome<T>,
) -> Result<TemplateBurn<T>, String> {
    let unbound_slots =
        fitshc::burn_wire::unbound_addr_slot_names(template_slots, chain_addrs, chain);
    if !unbound_slots.is_empty() {
        return Err(fitshc::burn_wire::unbound_addr_slot_error(
            unit_label,
            &unbound_slots,
        ));
    }
    warn_unmatched(
        chain,
        chain_addrs,
        &value_slot_names,
        &addr_slot_names,
        unit_label,
    );
    let mut scratch = std::collections::BTreeSet::new();
    match burn(&mut scratch) {
        fitshc::burn_wire::BurnOutcome::Burned { artifact, record } => Ok(TemplateBurn::Burned {
            artifact,
            record,
            face_json,
        }),
        fitshc::burn_wire::BurnOutcome::Invalid { reason } => {
            Err(format!("unit '{unit_label}': {reason}"))
        }
        fitshc::burn_wire::BurnOutcome::Recompile { reason, record } => {
            // fsr/c9d review D5: --require-burn refuses the fallback — no
            // artifact is served from a recompile.
            if require_burn {
                return Err(format!(
                    "unit '{unit_label}': --require-burn: the bindings did not \
                     burn ({reason}) — no artifact served"
                ));
            }
            eprintln!(
                "fitshc: warning: unit '{unit_label}': the bindings did not burn — \
                 serving a full recompile ({reason})"
            );
            Ok(TemplateBurn::Recompile { record })
        }
    }
}

/// The template pass of a binding-carrying unit (wire-B + fsr/c9d
/// D3(c)): compile the TEMPLATE face (empty chains, placeholder consts,
/// placeholder addresses — the sim_addrlist face, the same template
/// `fitshc burn` compiles), then apply the ONE burn law over the target
/// unit's slots. A burned unit ships THIS pass; a refused/fallback unit
/// yields an empty BurnFace and the caller serves the plain compile.
fn burn_template_face(
    session: &fitshc::BuildSession,
    source: &str,
    file_path: &str,
    cfg: &BuildConfig,
    common: &CommonArgs,
    chain: &[(String, fitshc::vm::fitshc::ConstOverride)],
    chain_addrs: &[(String, field::Address)],
    unit: Option<&str>,
    policy: &chain_policy::ChainPolicy,
) -> Result<BurnFace, String> {
    let mut face = BurnFace::empty();
    let mut cfg_t = cfg.clone();
    cfg_t.const_overrides = Vec::new();
    // D3(c): the template face carries PLACEHOLDER addresses for
    // name-only slots — the burn rewrites them from `chain_addrs`;
    // the strict compile-time resolution stays on the fallback/plain
    // pass (its `cfg.addr_overrides` is the same unified table).
    cfg_t.addr_overrides = Vec::new();
    cfg_t.placeholder_missing_consts = true;
    cfg_t.sim_addrlist = true;
    let t = session.compile(source, Path::new(file_path), &cfg_t, policy)?;
    let ((_, _, _, _, tests_t), fc_t) = &t;
    let principal_t = select_unit(tests_t, unit)?;
    let fc = fc_t
        .as_ref()
        .expect("build mode carries the flavor compile");
    let bs = if cfg.debug_flavor {
        &fc.burn_sources_debug
    } else {
        &fc.burn_sources_release
    };
    if !principal_t.is_lockscript() {
        let label = principal_t.name().to_string();
        let sto_t = tests_t
            .contracts
            .iter()
            .find(|(n, _)| n == &label)
            .map(|(_, c)| c.clone())
            .ok_or_else(|| format!("contract '{label}' missing after compile"))?
            .into_sto();
        // The unbound-placeholder gate (task 12's build law): a
        // value-less const no binding covers falls back to the real
        // compile, which answers the directed error. D5:
        // --require-burn refuses the fallback outright.
        let unbound_placeholder = has_unbound_placeholder(bs, chain);
        if common.require_burn && unbound_placeholder {
            return Err(format!(
                "unit '{label}': --require-burn: value-less const(s) \
                 carry no binding — the recompile fallback is refused, no \
                 artifact served"
            ));
        }
        if !unbound_placeholder {
            let rel_t = fitshc::burn_wire::build_burn_relocation(&label, &sto_t, bs, &bs.unclaimed)
                .map_err(|e| format!("burn relocation table: {e}"))?;
            let value_slot_names: Vec<String> =
                rel_t.slots.iter().map(|s| s.name.clone()).collect();
            let addr_slot_names: Vec<String> = rel_t
                .template
                .addrs
                .iter()
                .map(|a| a.name.clone())
                .collect::<Vec<_>>();
            // D3(c): BOTH roads of the unified table go through the
            // burn body — the value chain AND the address chain (the
            // template's placeholder slots rewrite to the resolved
            // addresses; the fallback/plain pass resolves the same
            // table at compile time, so the differential holds).
            match apply_template_burn(
                &label,
                common.require_burn,
                chain,
                chain_addrs,
                value_slot_names,
                addr_slot_names,
                rel_t
                    .template
                    .addrs
                    .iter()
                    .map(|a| (a.name.as_str(), a.default_addr.is_none())),
                // build.json's burn_relocation section describes
                // the TEMPLATE (the table every burn starts from).
                fitshc::burn_wire::burn_relocation_json(&rel_t),
                |scratch| {
                    fitshc::burn_wire::burn_contract_bindings(
                        &label,
                        &sto_t,
                        &rel_t,
                        &[],
                        &[],
                        chain,
                        chain_addrs,
                        scratch,
                        policy,
                    )
                },
            )? {
                TemplateBurn::Burned {
                    artifact,
                    record,
                    face_json,
                } => {
                    face.burned = Some(artifact);
                    face.burn_record = record;
                    face.burn_rel_json = Some(face_json);
                    // the shipped kernels/artifacts/tests
                    // material come from THIS template pass (the
                    // burned artifact is the burned template).
                    face.template_compile = Some(t);
                }
                TemplateBurn::Recompile { record } => {
                    face.burn_record = Some(record);
                }
            }
        }
    } else {
        //  (fsr/c9d): the build lane burns LOCKSCRIPTS too — the
        // same law the contract lane runs, one burn infrastructure.
        // D3(c): the address road rides the burn body here too — the
        // template's placeholder lib slots rewrite from
        // `chain_addrs` (the same unified table the fallback/plain
        // pass resolves at compile time).
        let label = principal_t.name().to_string();
        let script_t = tests_t
            .lockscripts
            .iter()
            .find(|s| s.name == label)
            .ok_or_else(|| format!("lockscript '{label}' missing after compile"))?;
        let unbound_placeholder = has_unbound_placeholder(bs, chain);
        if common.require_burn && unbound_placeholder {
            return Err(format!(
                "unit '{label}': --require-burn: value-less const(s) carry no \
                 binding — the recompile fallback is refused, no artifact \
                 served"
            ));
        }
        if !unbound_placeholder {
            let plan_t = fitshc::burn_wire::build_lockscript_burn_plan(script_t, bs)
                .map_err(|e| format!("burn relocation table: {e}"))?;
            let value_slot_names: Vec<String> =
                plan_t.consts.iter().map(|c| c.name.clone()).collect();
            let addr_slot_names: Vec<String> =
                plan_t.lib_slots.iter().map(|s| s.name.clone()).collect();
            match apply_template_burn(
                &label,
                common.require_burn,
                chain,
                chain_addrs,
                value_slot_names,
                addr_slot_names,
                plan_t
                    .lib_slots
                    .iter()
                    .map(|s| (s.name.as_str(), s.default_addr.is_none())),
                // The plan section of build.json describes the
                // TEMPLATE (the plan every burn starts from) —
                // the same face law as the contract lane's
                // burn_relocation section.
                fitshc::burn_wire::lockscript_plan_json(&plan_t),
                |scratch| {
                    fitshc::burn_wire::burn_lockscript_bindings(
                        &label,
                        script_t,
                        &plan_t,
                        &[],
                        &[],
                        chain,
                        chain_addrs,
                        scratch,
                        policy,
                    )
                },
            )? {
                TemplateBurn::Burned {
                    artifact,
                    record,
                    face_json,
                } => {
                    face.burned_script = Some(artifact);
                    face.burn_record = record;
                    face.burn_plan_json = Some(face_json);
                    face.template_compile = Some(t);
                }
                TemplateBurn::Recompile { record } => {
                    face.burn_record = Some(record);
                }
            }
        }
    }
    Ok(face)
}

/// The per-kernel lines and compile warnings of a build (the stdout face
/// before the unit's own `Burn:`/`Generated:` lines).
fn print_kernel_and_warnings(artifacts: &[fitshc::KernelArtifact], warnings: &[String]) {
    for a in artifacts {
        println!(
            "Calc kernel '{}': built from {} (profile {:#04x}, mem {} KiB, in {}, out {}, image {} B{})",
            a.name,
            a.source
                .as_ref()
                .map(|p| p.display().to_string())
                .unwrap_or_default(),
            a.profile_byte,
            a.mem_kib,
            a.input_max,
            a.output_max,
            a.image_len,
            if a.cache_hit { " [cache]" } else { "" },
        )
    }
    for w in warnings {
        println!("Warning: {w}");
    }
}

/// `-h` / `--help` page: the flags here mirror exactly what
/// `CommonArgs::parse` admits for `build` (per-arm sub restrictions) and
/// the main `fitshc --help` wording; keep them in sync.
fn print_build_usage() {
    println!(
        "fitshc build — compile contract/lockscript units (+ rv64im kernels) into\n\
         deployable bytes under <target>/<flavor>/<unit>.* (default flavor release)\n\
         \n\
         USAGE:\n\
         \x20   fitshc build [<file.fitsh>] [flags]\n\
         \x20   fitshc build --all                every [project] entry of the pack\n\
         \x20   (entry defaults to [project] main / a fitsh.toml above the cwd)\n\
         \n\
         FLAGS:\n\
         \x20   --unit Name            emit this unit when a file has several (default: last principal)\n\
         \x20   --release / --debug    flavor override (build default release; mutually exclusive)\n\
         \x20   --addr Name=addr       inherit/library CONTRACT address (repeatable; else [addr])\n\
         \x20   --const NAME=VAL       const override (repeatable; one literal-override grammar)\n\
         \x20   --header-path <dir>    extra header search dir (repeatable; after [header] paths)\n\
         \x20   --header-check         enable the cross-contract call checks (default off)\n\
         \x20   --require-burn         refuse the recompile fallback: every binding must burn\n\
         \x20                          into the template or the build fails (alias --no-fallback)\n\
         \x20   --calc name=path       explicit kernel override (repeatable)\n\
         \x20   --body name=path       explicit function body-file override (repeatable)\n\
         \x20   --prefer-artifacts     prefer prebuilt .hcf1/.elf over sources and body (alias\n\
         \x20                          --use-cache; resolution priority, not the build cache)\n\
         \x20   --no-cache             disable the shared kernel build cache (or FITSHC_NO_CACHE=1)\n\
         \x20   --strict               rebuild core/compiler_builtins (rv64imc/b: drops prebuilt +A caveat)\n\
         \x20   --profile P            rv64im|rv64imb|rv64imc|rv64imcb (default rv64im; hash rejected)\n\
         \x20   --in N --out N         kernel IO byte sizes for bare .elf packing (default 1024/1024)\n\
         \x20   --mem auto|N           memory window for bare .elf packing (default auto)\n\
         \x20   --target <dir>         artifact root (default <fitsh.toml dir>/target, or [build] target)\n\
         \x20   -o <path>              output path override\n\
         \x20   --guard-level L        runtime guard level 0-3 / L0-L3 (default L2)\n\
         \x20   --assert-as-require-line / --no-assert-as-require-line\n\
         \x20                          rewrite failing `assert` into a failing `require` line\n\
         \x20                          (receipt carries the source line); implied by --debug\n\
         \x20                          unless overridden\n\
         \x20   --require-as-assert / --no-require-as-assert\n\
         \x20                          the inverse rewrite; mutually exclusive with the above\n\
         \x20   --verbose              print resolved kernel details\n\
         \x20   -h, --help             show this help message"
    );
}

pub(super) fn cmd_build(args: &[String], policy: &chain_policy::ChainPolicy) -> Result<(), String> {
    let common = CommonArgs::parse(args, "build", policy)?;
    if common.help {
        print_build_usage();
        return Ok(());
    }
    if common.rest.len() > 1 {
        // Golden C11: no hint pointing at the retired --fee/--nonce flags
        // the plain unexpected-argument error stands.
        return Err(format!("unexpected argument '{}'", common.rest[1]));
    }
    let debug_flavor = common.flavor_debug.unwrap_or(false);
    let flavor = flavor_of(debug_flavor);
    let cli = common.rest.first().map(Path::new);
    let targets =
        fitshcfg::resolve_build_targets(cli, common.all, common.unit.as_deref(), flavor, policy)?;
    // one transaction per command — every unit compiles first, all
    // writes land with a single `commit()` after the loop; any compile
    // failure (`?` below) drops the transaction, leaving the artifact dirs
    // untouched (not even created).
    let mut txn = fitshc::publish::Publish::new();
    // one reuse map for the whole command (cross-unit identical kernels).
    let session = fitshc::BuildSession::default();
    // probe rustc/cargo once. Prefer the first unit's [toolchain] pin.
    let toolchain_versions = {
        let pin = targets.first().and_then(|t| {
            fitshcfg::load_for_entry_flavor(&t.file, flavor, policy)
                .ok()
                .and_then(|f| f.rustc)
        });
        Some(fitshc::rustbuild::probe_toolchain_versions(pin.as_deref())?)
    };
    // `Generated:` lines are printed only after commit succeeds.
    let mut generated: Vec<String> = Vec::new();
    for target in targets {
        let file_path = target.file.display().to_string();
        let fcfg = fitshcfg::load_for_entry_flavor(Path::new(&file_path), flavor, policy)?;
        let source =
            fs::read_to_string(&file_path).map_err(|e| format!("reading {file_path}: {e}"))?;
        let mut cfg = common.compile_config(&fcfg, debug_flavor, BuildPolicy::Build)?;
        let strict = cfg.strict;
        // fsr/c9d review D1(b): the unified binding table. Address values
        // riding the const chain bind address slots through the value road,
        // BELOW the [addr]/--addr layers (the wire law: chain_addrs >
        // chain-value-road). The combined table is both the burn's address
        // road AND the fallback/plain pass's compile-time resolution, so the
        // two roads agree byte for byte.
        let const_chain: Vec<(String, fitshc::vm::fitshc::ConstOverride)> = {
            let mut merged: BTreeMap<String, fitshc::vm::fitshc::ConstOverride> =
                fitshcfg::const_scalar_overrides(&fcfg, policy)?
                    .into_iter()
                    .collect();
            merged.extend(common.consts.clone());
            merged.into_iter().collect()
        };
        let chain_addrs: Vec<(String, field::Address)> = {
            let mut merged: BTreeMap<String, field::Address> = BTreeMap::new();
            for (n, v) in &const_chain {
                if let fitshc::vm::fitshc::ConstOverride::Address(a) = v {
                    merged.insert(n.clone(), *a);
                }
            }
            for (n, a) in fitshcfg::merge_addrs(common.addrs.clone(), &fcfg.addr) {
                merged.insert(n, a);
            }
            merged.into_iter().collect()
        };
        cfg.toolchain_versions = toolchain_versions.clone();
        cfg.addr_overrides = chain_addrs.clone();
        cfg.const_overrides = const_chain;

        // wire-B (plan tasks 8/10) + fsr/c9d review D3(c): bindings
        // present → the burn law first (the template pass in
        // `burn_template_face`). With no bindings the plain compile below is
        // byte-identical to the pre-wire-B behavior (zero drift).
        let chain = cfg.const_overrides.clone();
        let mut burn_face = BurnFace::empty();
        if !chain.is_empty() {
            burn_face = burn_template_face(
                &session,
                &source,
                &file_path,
                &cfg,
                &common,
                &chain,
                &chain_addrs,
                target.unit.as_deref(),
                policy,
            )?;
        }
        let BurnFace {
            mut burned,
            burned_script,
            mut burn_plan_json,
            mut burn_rel_json,
            mut burn_record,
            mut template_compile,
        } = burn_face;
        if let Some(r) = burn_record.as_mut() {
            r.source_sha256 = fitshc::burn_wire::sha256_hex(source.as_bytes());
        }
        let burned_served = burned.is_some() || burned_script.is_some();
        // the flavor compile rides along so the burn relocation
        // table can be built from the same pass as the shipped artifact.
        // Wire-B: a burned artifact ships the TEMPLATE pass (the artifact is
        // the burned template; kernels/artifacts are pass-invariant).
        let (((_, _, _), artifacts, warnings, func_sources, tests), flavor_compile) =
            if burned_served {
                template_compile
                    .take()
                    .expect("burned implies a template pass")
            } else {
                session.compile(&source, Path::new(&file_path), &cfg, policy)?
            };

        print_kernel_and_warnings(&artifacts, &warnings);

        let principal = select_unit(&tests, target.unit.as_deref())?;
        let flavor_dir = artifact_dir(&fcfg, common.target_dir.as_deref(), debug_flavor)?;
        let unit_name = principal.name().to_string();
        let build_sources = {
            let path = Path::new(&file_path);
            let mut body_files: Vec<PathBuf> = func_sources
                .iter()
                .map(|(_, src)| src.as_str())
                .filter(|src| *src != file_path)
                .map(PathBuf::from)
                .collect();
            if let Some(p) = &fcfg.path {
                body_files.push(p.clone());
            }
            if let Some(p) = &fcfg.overlay_path {
                body_files.push(p.clone());
            }
            let kernel_rs: Vec<PathBuf> = artifacts
                .iter()
                .filter(|a| a.rustc_version.is_some())
                .filter_map(|a| a.source.clone())
                .collect();
            fitshc::repro::collect_sources_under(path, &fcfg.base_dir, &body_files, &kernel_rs)?
        };
        if principal.is_lockscript() {
            let script = tests
                .lockscripts
                .iter()
                .find(|s| s.name == principal.name())
                .ok_or_else(|| {
                    format!("lockscript '{}' missing after compile", principal.name())
                })?;
            //  (fsr/c9d): a burned build ships the BURNED script (its
            // lockboxes/libs and the re-derived merkle address); the
            // template pass in `tests`/`flavor_compile` is only the burn's
            // starting face. A plain build ships the compile as before.
            let script_face = burned_script.as_ref().unwrap_or(script);
            let lines = ship_lockscript_unit(
                &mut txn,
                &flavor_dir,
                &unit_name,
                &fcfg,
                &artifacts,
                &build_sources,
                script_face,
                burned_script.is_some(),
                chain.len(),
                burn_record.take(),
                burned_served,
                burn_plan_json.take(),
                flavor_compile.as_ref(),
                debug_flavor,
                &cfg,
                &common,
                strict,
            )?;
            generated.extend(lines);
            continue;
        }
        let contract_name = principal.name().to_string();
        let contract = tests
            .contracts
            .iter()
            .find(|(n, _)| n == &contract_name)
            .map(|(_, c)| c.clone())
            .ok_or_else(|| format!("contract '{contract_name}' missing after compile"))?;
        let smaps: Vec<(String, fitshc::vm::SourceMap)> = tests
            .contract_source_maps
            .iter()
            .find(|(n, _)| n == &contract_name)
            .map(|(_, m)| m.clone())
            .unwrap_or_default();
        // the burned artifact IS the shipped sto
        // (byte-identical to the recompile with the same bindings — the C9
        // differential law); the plain compile serves the fallback and the
        // no-bindings builds.
        let sto = match burned.take() {
            Some(a) => {
                println!(
                    "Burn: '{unit_name}' bindings burned into the template ({} binding(s))",
                    chain.len()
                );
                a
            }
            None => contract.into_sto(),
        };
        let lines = ship_contract_unit(
            &mut txn,
            &flavor_dir,
            &unit_name,
            &fcfg,
            &artifacts,
            &build_sources,
            &sto,
            &smaps,
            &func_sources,
            burned_served,
            burn_record,
            burn_rel_json.take(),
            flavor_compile.as_ref(),
            debug_flavor,
            &cfg,
            &common,
            strict,
        )?;
        generated.extend(lines);
    }
    txn.commit()?;
    for line in generated {
        println!("{line}");
    }
    Ok(())
}

/// The lockscript ship arm: encode the script face, stage
/// `<unit>.lockscript` plus both manifest names (unit + address), write
/// build.json with the template plan face and return the `Generated:` lines
/// (printed only after the whole command's commit succeeds).
#[allow(clippy::too_many_arguments)]
fn ship_lockscript_unit(
    txn: &mut fitshc::publish::Publish,
    flavor_dir: &Path,
    unit_name: &str,
    fcfg: &FitshToml,
    artifacts: &[fitshc::KernelArtifact],
    build_sources: &[fitshc::repro::SourceEntry],
    script_face: &fitshc::vm::fitshc::CompiledLockscript,
    burned_face: bool,
    binding_count: usize,
    burn_record: Option<fitshc::burn_wire::BurnRecord>,
    burned_served: bool,
    burn_plan_json: Option<Value>,
    flavor_compile: Option<&fitshc::vm::fitshc::FlavorCompile>,
    debug_flavor: bool,
    cfg: &BuildConfig,
    common: &CommonArgs,
    strict: bool,
) -> Result<Vec<String>, String> {
    let bytes = fitshc::vm::fitshc::lockscript::encode_lockscript_bytes(script_face);
    let manifest = fitshc::lockscript_manifest::lockscript_manifest_json(script_face);
    if burned_face {
        println!(
            "Burn: '{unit_name}' bindings burned into the template ({} binding(s))",
            binding_count
        );
    }
    txn.stage(
        &flavor_dir,
        &format!("{unit_name}.lockscript"),
        bytes.clone(),
    );
    let manifest_bytes = serde_json::to_string_pretty(&manifest).unwrap_or_default();
    txn.stage(
        &flavor_dir,
        &format!("{unit_name}.lockscript.json"),
        manifest_bytes.clone().into_bytes(),
    );
    txn.stage(
        &flavor_dir,
        &format!("{}.lockscript.json", script_face.address.to_readable()),
        manifest_bytes.into_bytes(),
    );
    // the burn record's output hash fills
    // here (a fallback marks itself, task 8) — the same face law the
    // contract arm applies.
    let burn_record = burn_record.map(|mut r| {
        if !burned_served {
            r.output_sha256 = fitshc::burn_wire::sha256_hex(&bytes);
            r.recompiled = true;
        }
        r
    });
    write_build_json_staged(
        txn,
        flavor_dir,
        unit_name,
        fcfg,
        artifacts,
        build_sources,
        &bytes,
        Some(script_face.address.to_readable()),
        cfg.header_check,
        common.prefer_artifacts,
        strict,
        cfg.assert_lines,
        cfg.guard_level,
        cfg.require_as_assert,
        cfg.debug_flavor,
        // the lockscript unit's relocation plan (the
        // wire-A `None` placeholder's face — leaves' lockbox entries,
        // lib slots, value-slot verdicts).  (fsr/c9d): a burned
        // build carries the TEMPLATE's plan (the plan every burn
        // starts from — the contract lane's burn_relocation law); a
        // plain build derives it from the shipped compile.
        match burn_plan_json {
            Some(j) => Some(j),
            None => {
                let fc = flavor_compile.expect("build carries the flavor compile");
                let bs = if debug_flavor {
                    &fc.burn_sources_debug
                } else {
                    &fc.burn_sources_release
                };
                Some(
                    fitshc::burn_wire::build_lockscript_burn_plan(script_face, bs)
                        .map(|plan| fitshc::burn_wire::lockscript_plan_json(&plan))
                        .map_err(|e| format!("burn relocation table: {e}"))?,
                )
            }
        },
        burn_record.as_ref(),
    )?;
    Ok(vec![
        format!("Generated: {}/{unit_name}.lockscript", flavor_dir.display()),
        format!(
            "Generated: {}/{}.lockscript.json",
            flavor_dir.display(),
            script_face.address.to_readable()
        ),
    ])
}

/// The contract ship arm: normalize the per-function provenance paths,
/// render the contractmap, stage `<unit>.code` + contractmap + kernel
/// containers, write build.json with the relocation face and return the
/// `Generated:` lines.
#[allow(clippy::too_many_arguments)]
fn ship_contract_unit(
    txn: &mut fitshc::publish::Publish,
    flavor_dir: &Path,
    unit_name: &str,
    fcfg: &FitshToml,
    artifacts: &[fitshc::KernelArtifact],
    build_sources: &[fitshc::repro::SourceEntry],
    sto: &ContractSto,
    smaps: &[(String, fitshc::vm::SourceMap)],
    func_sources: &[(String, String)],
    burned_served: bool,
    burn_record: Option<fitshc::burn_wire::BurnRecord>,
    burn_rel_json: Option<Value>,
    flavor_compile: Option<&fitshc::vm::fitshc::FlavorCompile>,
    debug_flavor: bool,
    cfg: &BuildConfig,
    common: &CommonArgs,
    strict: bool,
) -> Result<Vec<String>, String> {
    // the relocation table + burnable list come
    // from the same compile pass as the artifact (the flavor wrapper's
    // burn sources are per-flavor; pick the shipped one). A table failure
    // is a compile-side error (emitter bug class), so it fails the build.
    // Wire-B: a burned artifact carries the TEMPLATE's table (already
    // rendered in the burn block above).
    let relocation_json: Option<Value> = match burn_rel_json {
        Some(j) => Some(j),
        None => {
            let sources = flavor_compile.map(|fc| {
                if debug_flavor {
                    &fc.burn_sources_debug
                } else {
                    &fc.burn_sources_release
                }
            });
            match sources {
                Some(bs) => {
                    let rel = fitshc::vm::fitshc::compiler::build_burn_relocation(
                        unit_name,
                        sto,
                        bs,
                        &bs.unclaimed,
                    )
                    .map_err(|e| format!("burn relocation table: {e}"))?;
                    Some(fitshc::burn_wire::burn_relocation_json(&rel))
                }
                None => None,
            }
        }
    };
    let code_bytes = sto.encode();
    // the burn record's output hash fills here
    // (a fallback marks itself, task 8: the output says the artifact came
    // from the recompile).
    let burn_record = burn_record.map(|mut r| {
        if !burned_served {
            r.output_sha256 = fitshc::burn_wire::sha256_hex(&code_bytes);
            r.recompiled = true;
        }
        r
    });
    // Audit A1 IA-BUILD-14: `funcs[].source` in the contractmap used to echo
    // the caller's path spelling (`go.fi` vs `/abs/go.fi` for the same
    // build), so the two provenance records of one build disagreed with each
    // other. Normalize to the build.json convention (relative to the
    // fitsh.toml base dir); anything unresolvable or outside the base dir
    // keeps its spelling (the source-manifest step above rejects
    // outside-root user sources anyway). The un-normalized `func_sources`
    // stay upstream for `build_sources`, whose entry filter compares
    // against the raw invocation path.
    let contractmap_sources: Vec<(String, String)> = {
        // Match `collect_sources_under`: an absent fitsh.toml anchors the
        // provenance root at the process cwd.
        let root_dir = if fcfg.base_dir.as_os_str().is_empty() {
            Path::new(".")
        } else {
            fcfg.base_dir.as_path()
        };
        let root = fs::canonicalize(root_dir).unwrap_or_else(|_| root_dir.to_path_buf());
        func_sources
            .iter()
            .map(|(k, src)| {
                let norm = fs::canonicalize(src)
                    .ok()
                    .and_then(|abs| fitshc::repro::rel_under(&abs, &root).ok());
                (k.clone(), norm.unwrap_or_else(|| src.clone()))
            })
            .collect()
    };
    let map = contract_map_json(smaps, unit_name, sto, &contractmap_sources);
    txn.stage(flavor_dir, &format!("{unit_name}.code"), code_bytes.clone());
    txn.stage(
        flavor_dir,
        &format!("{unit_name}.contractmap.json"),
        serde_json::to_string_pretty(&map)
            .unwrap_or_default()
            .into_bytes(),
    );
    for a in artifacts {
        txn.stage(
            flavor_dir,
            &format!("{}.hcf1", a.name),
            a.container_bytes.clone(),
        );
    }
    write_build_json_staged(
        txn,
        flavor_dir,
        unit_name,
        fcfg,
        artifacts,
        build_sources,
        &code_bytes,
        None,
        cfg.header_check,
        common.prefer_artifacts,
        strict,
        cfg.assert_lines,
        cfg.guard_level,
        cfg.require_as_assert,
        cfg.debug_flavor,
        relocation_json,
        burn_record.as_ref(),
    )?;
    Ok(vec![format!(
        "Generated: {}/{unit_name}.code",
        flavor_dir.display()
    )])
}

// BUILD-TEST-PLAN : the old `Stage` (staging dir + renames) is replaced
// by `fitshc::publish::Publish` — an in-memory transaction with file-level
// backup + rename rollback, committed once per command.

fn contract_map_json(
    smaps: &[(String, fitshc::vm::SourceMap)],
    name: &str,
    sto: &fitshc::vm::contract::ContractSto,
    func_sources: &[(String, String)],
) -> Value {
    let mut func_maps = Vec::new();
    for (fname, sm) in smaps {
        if let Ok(json_str) = sm.to_json()
            && let Ok(mut v) = serde_json::from_str::<Value>(&json_str)
        {
            if let Some(obj) = v.as_object_mut() {
                obj.insert("name".to_string(), json!(fname));
                if let Some(types) = declared_param_types(sto, fname, obj) {
                    obj.insert("param_types".to_string(), json!(types));
                }
                if let Some((_, src)) = func_sources.iter().find(|(k, _)| k == fname) {
                    obj.insert("source".to_string(), json!(src));
                }
            }
            func_maps.push(v);
        }
    }
    json!({
        "contract": name,
        "inherits": sto.inherit.as_list().iter().map(|a| a.to_readable()).collect::<Vec<_>>(),
        "libs": sto.library.as_list().iter().map(|a| a.to_readable()).collect::<Vec<_>>(),
        "funcs": func_maps
    })
}

// P1 exception (clippy::too_many_arguments): fitshc tx-construction / test-front parameter table (toolchain)
#[allow(clippy::too_many_arguments)]
fn write_build_json_staged(
    txn: &mut fitshc::publish::Publish,
    dir: &Path,
    unit: &str,
    fcfg: &FitshToml,
    artifacts: &[fitshc::KernelArtifact],
    sources: &[fitshc::repro::SourceEntry],
    bytes: &[u8],
    address: Option<String>,
    header_check: bool,
    prefer_artifacts: bool,
    strict: bool,
    // Audit A1 IA-BUILD-02: these three also change the `.code` bytes
    // (assert-line receipts embed file:line; the debug flavor keeps debug
    // code), so the build.json that "fully describes the build" must record
    // them or a byte drift cannot be explained from the manifest.
    assert_as_require_line: bool,
    // the build's runtime guard level — a flag that changes
    // `.code` bytes MUST be recorded here ( positioning statement).
    guard_level: fitshc::vm::lang::syntax::GuardLevel,
    require_as_assert: bool,
    debug_flavor: bool,
    // the burn relocation table + burnable list of
    // this build (Wire-B: the lockscript units carry their plan — leaves'
    // lockbox entries, lib slots, value-slot verdicts).
    relocation_json: Option<Value>,
    // the burn record (template/relocation/output
    // hashes, resolved binding values, burned|recompiled) — present only
    // when the unit's bindings went through the burn law.
    record: Option<&fitshc::burn_wire::BurnRecord>,
) -> Result<(), String> {
    let fitsh_toml_sha256 = match &fcfg.path {
        Some(p) => {
            let raw = fs::read(p).map_err(|e| format!("read {}: {e}", p.display()))?;
            json!(hex::encode(fitshc::vm::calc::sha256_bytes(&raw)))
        }
        None => json!(null),
    };
    let sources_json: Vec<_> = sources
        .iter()
        .map(|s| json!({ "path": s.path, "sha256": s.sha256 }))
        .collect();
    // Use the same project root as the source manifest. Absolute paths are
    // kept only for dependencies that have no project-relative spelling.
    let base = if fcfg.base_dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        fcfg.base_dir.as_path()
    };
    let project_root = base
        .canonicalize()
        .map_err(|e| format!("resolve project root {}: {e}", base.display()))?;
    let kernels_json: Vec<_> = artifacts
        .iter()
        .map(|a| {
            let mut k = json!({
                "name": a.name,
                "rustc": a.rustc_version,
                "cargo": a.cargo_version,
                "recipe": a.recipe,
                "image_id": a.image_id,
            });
            if !a.deps.is_empty() {
                let deps: Vec<_> = a
                    .deps
                    .iter()
                    .map(|(path, sha)| {
                        json!({
                            "path": fitshc::repro::dependency_path(path, &project_root),
                            "sha256": sha,
                        })
                    })
                    .collect();
                k.as_object_mut()
                    .unwrap()
                    .insert("deps".into(), json!(deps));
            }
            k
        })
        .collect();
    let mut doc = json!({
        "fitshc": env!("CARGO_PKG_VERSION"),
        "unit": unit,
        "fitsh_toml_sha256": fitsh_toml_sha256,
        "sources": sources_json,
        "kernels": kernels_json,
        "output": { "sha256": hex::encode(fitshc::vm::calc::sha256_bytes(bytes)) },
        "flags": {
            "header_check": header_check,
            "prefer_artifacts": prefer_artifacts,
            "strict": strict,
            "assert_as_require_line": assert_as_require_line,
            // levels are policy — same source at different
            // levels = different artifacts; the manifest pins which level
            // produced these bytes (reproducibility anchor).
            "guard_level": guard_level.name(),
            "require_as_assert": require_as_assert,
            "debug_flavor": debug_flavor,
        },
    });
    if let Some(addr) = address {
        doc.as_object_mut()
            .unwrap()
            .insert("address".into(), json!(addr));
    }
    if let Some(rel) = relocation_json {
        doc.as_object_mut()
            .unwrap()
            .insert("burn_relocation".into(), rel);
    }
    if let Some(rec) = record {
        doc.as_object_mut()
            .unwrap()
            .insert("burn".into(), fitshc::burn_wire::burn_record_json(rec));
    }
    txn.stage(
        dir,
        &format!("{unit}.build.json"),
        serde_json::to_string_pretty(&doc)
            .unwrap_or_default()
            .into_bytes(),
    );
    Ok(())
}

/// Parameter type names for one contract-map function entry. The source map
/// carries the declared parameter *names*; the stored `pmdf` carries the
/// declared *types* — which for untyped parameters is the empty `()`
/// signature, so every name with no matching type is reported as "any".
/// `None` for entries without a plain-function signature (abstract hooks).
fn declared_param_types(
    sto: &ContractSto,
    fname: &str,
    obj: &serde_json::Map<String, Value>,
) -> Option<Vec<String>> {
    if fname.starts_with("abstract::") {
        return None;
    }
    let sign = fitshc::vm::calc_func_sign(fname);
    let func = sto.userfuncs.iter().find(|f| f.sign.0 == sign)?;
    let declared = func.pmdf.param_types().unwrap_or_default();
    let names = obj
        .get("params")
        .and_then(|v| v.as_array())
        .map(|arr| arr.len())
        .unwrap_or(0);
    Some(if declared.len() == names && names > 0 {
        declared.iter().map(|t| t.name().to_string()).collect()
    } else if declared.is_empty() {
        vec!["any".to_string(); names]
    } else {
        // pmdf and source-map names disagree (hand-written code edge): every
        // declared type stays, anything beyond it is "any".
        let mut out: Vec<String> = declared.iter().map(|t| t.name().to_string()).collect();
        out.resize(names.max(declared.len()), "any".to_string());
        out
    })
}

// `burn_relocation_json` moved to `fitshc::burn_wire` (the burn
// record hash and the manifest render from ONE serialization).
