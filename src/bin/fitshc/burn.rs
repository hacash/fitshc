//! `fitshc burn`: burn one unit's bindings into the compiled template — the
//! `Unit@instance` artifact writer.
//!
//! `fitshc burn <file.fitsh> --unit Unit@instance [flags]` compiles the
//! TEMPLATE itself (empty binding chain, value-less consts on their burn
//! placeholders, bare `library`/`inherit` names on their deterministic
//! test-mode placeholders), folds the binding chain
//! `fitsh.toml [const]/[addr] < --state < --const/--addr`, and applies the
//! ONE burn law (`burn_wire`) — the same function the test track's deploy
//! braces, the lockscript instantiation and `fitshc build` run through. The
//! artifacts land as `<target>/<flavor>/<unit>@<instance>.code` (or
//! `.lockscript`) plus the plan-task-10 record as
//! `<unit>@<instance>.burn.json` (fsr/c9d review D4: the provenance face
//! persists next to the artifact — template/relocation/output hashes,
//! resolved bindings, burned|recompiled — instead of living only on stdout;
//! no `contractmap.json`, no `build.json`). `--require-burn` (alias
//! `--no-fallback`) refuses the recompile fallback: every binding must hit a
//! burnable slot of THIS unit, or no artifact ships (fsr/c9d review D5).

use super::*;
use field::*;
use std::fs;

pub(super) fn cmd_burn(args: &[String], policy: &chain_policy::ChainPolicy) -> Result<(), String> {
    let common = CommonArgs::parse(args, "burn", policy)?;
    if common.rest.len() > 1 {
        return Err(format!("unexpected argument '{}'", common.rest[1]));
    }
    let debug_flavor = common.flavor_debug.unwrap_or(false);
    let flavor = flavor_of(debug_flavor);
    // The instance spec is the command's whole point: `--unit Unit@instance`.
    let spec = common
        .unit
        .clone()
        .ok_or("burn names an instance: --unit Unit@instance (e.g. --unit C@prod)")?;
    if spec.matches('@').count() != 1 {
        return Err(format!(
            "--unit '{spec}': burn writes one instance — spell it Unit@instance \
             (unit name @ instance name)"
        ));
    }
    let (unit_name, instance) = spec.split_once('@').unwrap();
    if unit_name.is_empty() || instance.is_empty() {
        return Err(format!(
            "--unit '{spec}': both the unit name and the instance name must be non-empty"
        ));
    }
    // fsr/c9d review D7(a): the spec names a file. The instance label is a
    // user-invented name — strict charset; the unit part is a source
    // identifier — path-safe only (`deploy`/`unlock`/`verify` reuse the same
    // helpers).
    check_path_safe_name("unit name", unit_name)?;
    check_instance_label("instance name", instance)?;
    let (file_path, fcfg) = resolve_entry_file(common.rest.first(), flavor, policy)?;
    let source = fs::read_to_string(&file_path).map_err(|e| format!("reading {file_path}: {e}"))?;
    let cfg_t = common.compile_config(&fcfg, debug_flavor, BuildPolicy::Burn)?;
    let strict = cfg_t.strict;

    // The binding chain (plan task 9's priority, low → high):
    // fitsh.toml [const]/[addr] < --state < --const/--addr. D2 ruling
    // (2026-12-07): a const Address value is a first-class address binding
    // (the value road). The ONE order every lane uses:
    //   address-specific layers (fitsh.toml [addr] < state anchor < CLI
    //   --addr) win over the value road (fitsh.toml [const] < state const <
    //   CLI --const), which wins over the source inline default and the
    //   automatic resolution / fresh counter.
    let state_path = resolve_state_arg(Path::new(&file_path), &common.state, flavor, policy)?;
    let (chain_consts, state) = fold_const_chain(&fcfg, &common.consts, state_path, policy)?;
    let chain_addrs = fold_addr_chain(
        &chain_consts,
        &fcfg.addr,
        state.as_ref(),
        &common.addrs,
        policy,
    );

    // The template compile: the same face the burn wiring's template passes
    // use (empty chains, placeholder consts, placeholder addresses).

    let tc = fitshc::compile_template(&source, Path::new(&file_path), &cfg_t, policy)?;
    let tests = if debug_flavor {
        &tc.tests_debug
    } else {
        &tc.tests_release
    };
    let bs = if debug_flavor {
        &tc.burn_debug
    } else {
        &tc.burn_release
    };
    let principal = select_unit(tests, Some(unit_name))?;
    let flavor_dir = artifact_dir(&fcfg, common.target_dir.as_deref(), debug_flavor)?;

    // The gates both lanes share, then the ONE burn application (plan task
    // 12: the same function everywhere).
    let unbound_placeholders: Vec<&String> = bs
        .placeholder_consts
        .iter()
        .filter(|n| !chain_consts.iter().any(|(bn, _)| bn == *n))
        .collect();
    let ctx = BurnCtx {
        spec: &spec,
        unit_name,
        source: &source,
        file_path: Path::new(&file_path),
        fcfg: &fcfg,
        cfg_t: &cfg_t,
        debug_flavor,
        strict,
        require_burn: common.require_burn,
        chain_consts: &chain_consts,
        chain_addrs: &chain_addrs,
    };
    let outcome = if !unbound_placeholders.is_empty() {
        fallback_lane(&ctx, principal, tests, bs, &unbound_placeholders, policy)?
    } else if principal.is_lockscript() {
        lockscript_lane(&ctx, tests, bs, policy)?
    } else {
        contract_lane(&ctx, tests, bs, policy)?
    };
    let LaneOutcome {
        artifact_bytes,
        manifest,
        record: outcome_record,
        recompiled: recompiled_face,
    } = outcome;

    // The record: filled/adjusted with the final artifact hash and the
    // recompiled face (plan task 8: the output says where the artifact came
    // from; plan task 10: the four hashes + the resolved binding values).
    let mut record = outcome_record.unwrap_or_else(|| fitshc::burn_wire::BurnRecord {
        unit: spec.clone(),
        template_sha256: String::new(),
        relocation_sha256: String::new(),
        source_sha256: String::new(),
        bindings: Vec::new(),
        output_sha256: String::new(),
        recompiled: false,
        reason: None,
    });
    record.output_sha256 = fitshc::burn_wire::sha256_hex(&artifact_bytes);
    record.source_sha256 = fitshc::burn_wire::sha256_hex(source.as_bytes());
    record.recompiled = recompiled_face;
    // fsr/c9d review D4: the record rides the instance — the provenance face
    // persists as `<unit>@<instance>.burn.json` next to the artifact (the
    // stdout print stays for humans; build.json stays build-only).
    let record_bytes = serde_json::to_string_pretty(&record.to_json())
        .unwrap_or_default()
        .into_bytes();
    let mut txn = fitshc::publish::Publish::new();
    if principal.is_lockscript() {
        txn.stage(
            &flavor_dir,
            &format!("{spec}.lockscript"),
            artifact_bytes.clone(),
        );
        // the instance manifest (`unlock --unit u@i` reads this name,
        // and the address-named archive is the same face a build emits).
        if let Some((addr, bytes)) = &manifest {
            txn.stage(
                &flavor_dir,
                &format!("{spec}.lockscript.json"),
                bytes.clone(),
            );
            txn.stage(
                &flavor_dir,
                &format!("{addr}.lockscript.json"),
                bytes.clone(),
            );
        }
    } else {
        txn.stage(&flavor_dir, &format!("{spec}.code"), artifact_bytes.clone());
    }
    txn.stage(&flavor_dir, &format!("{spec}.burn.json"), record_bytes);
    txn.commit()?;
    print_burn_report(
        &spec,
        principal.is_lockscript(),
        &flavor_dir,
        &record,
        &artifact_bytes,
        recompiled_face,
        manifest.as_ref(),
    );
    Ok(())
}

// ===========================================================================
// The burn command's two lanes + the unbound-placeholder fallback face
// ===========================================================================

/// The burn command's context: the folded binding chain plus everything the
/// recompile fallback needs (both burn lanes and the fallback face share it).
struct BurnCtx<'a> {
    /// The full `Unit@instance` spec (also the artifact file stem).
    spec: &'a str,
    /// The unit part of the spec (the compile-side unit selector).
    unit_name: &'a str,
    source: &'a str,
    file_path: &'a Path,
    fcfg: &'a FitshToml,
    cfg_t: &'a BuildConfig,
    debug_flavor: bool,
    strict: bool,
    require_burn: bool,
    chain_consts: &'a [(String, fitshc::vm::fitshc::ConstOverride)],
    chain_addrs: &'a [(String, Address)],
}

/// The outcome of one burn lane: the artifact bytes, the lockscript
/// manifest face `(address, json bytes)` (lockscript lanes only), the
/// assembled record and the recompiled marker.
struct LaneOutcome {
    artifact_bytes: Vec<u8>,
    manifest: Option<(String, Vec<u8>)>,
    record: Option<fitshc::burn_wire::BurnRecord>,
    recompiled: bool,
}

/// A lockscript's manifest face: `(address, pretty json bytes)` — the
/// `(address, manifest bytes)` pair every lockscript artifact carries.
fn script_manifest(script: &fitshc::vm::fitshc::CompiledLockscript) -> (String, Vec<u8>) {
    (
        script.address.to_readable(),
        serde_json::to_string_pretty(&fitshc::lockscript::lockscript_manifest_json(script))
            .unwrap_or_default()
            .into_bytes(),
    )
}

/// fsr/c9d review D5: the unmatched-binding gate shared by both lanes —
/// under `--require-burn` a chain name that hits no slot of THIS unit is a
/// hard error (a burn names exactly ONE unit); otherwise it only warns.
fn gate_unmatched(
    ctx: &BurnCtx,
    value_slots: &[String],
    addr_slots: &[String],
) -> Result<(), String> {
    let unmatched = unmatched_bindings(ctx.chain_consts, ctx.chain_addrs, value_slots, addr_slots);
    if ctx.require_burn
        && (!unmatched.consts.is_empty()
            || !unmatched.addrs.is_empty()
            || !unmatched.wrong_typed.is_empty())
    {
        return Err(format!(
            "burn '{}': --require-burn: binding(s) hit no slot of this unit \
             ([{}]) — no artifact ships",
            ctx.spec,
            unmatched
                .consts
                .iter()
                .chain(unmatched.addrs.iter())
                .chain(unmatched.wrong_typed.iter())
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    warn_unmatched(
        ctx.chain_consts,
        ctx.chain_addrs,
        value_slots,
        addr_slots,
        ctx.spec,
    );
    Ok(())
}

/// fsr/c9d review D5: a zero-hit face serves the pristine template — under
/// `--require-burn` that is a refusal. `hit` = the burn law reported a
/// binding actually applied (`record.is_some()`); a Burned outcome whose
/// record is None burned nothing, which is the refused face.
fn refuse_pristine_template(ctx: &BurnCtx, hit: bool) -> Result<(), String> {
    if ctx.require_burn && !hit {
        return Err(format!(
            "burn '{}': --require-burn: no binding hit this unit's \
             slots — the pristine template is refused, no artifact ships",
            ctx.spec
        ));
    }
    Ok(())
}

/// fsr/c9d review D5: the Recompile arm shared by both lanes — refuse under
/// `--require-burn`, else warn and serve the full recompile (`with_manifest`
/// is the lockscript lane's extra manifest face).
fn recompile_lane_face(
    ctx: &BurnCtx,
    reason: &str,
    record: fitshc::burn_wire::BurnRecord,
    with_manifest: bool,
    policy: &chain_policy::ChainPolicy,
) -> Result<LaneOutcome, String> {
    if ctx.require_burn {
        return Err(format!(
            "burn '{}': --require-burn: the bindings did not burn \
             ({reason}) — no artifact ships",
            ctx.spec
        ));
    }
    eprintln!(
        "fitshc: warning: burn '{}': the bindings did not burn — \
         serving a full recompile ({reason})",
        ctx.spec
    );
    let (bytes, script_face) = recompile_fallback(
        ctx.source,
        ctx.file_path,
        ctx.fcfg,
        ctx.cfg_t,
        ctx.chain_consts,
        ctx.chain_addrs,
        ctx.debug_flavor,
        ctx.unit_name,
        ctx.strict,
        policy,
    )?;
    let manifest = match (with_manifest, &script_face) {
        (true, Some(s)) => Some(script_manifest(s)),
        _ => None,
    };
    Ok(LaneOutcome {
        artifact_bytes: bytes,
        manifest,
        record: Some(record),
        recompiled: true,
    })
}

/// The unbound-placeholder fallback face (fsr/c9d review P3): a value-less
/// const no binding covers — the recompile answers the directed error (the
/// build law — never a placeholder artifact), the record carries the REAL
/// template face hashes and the reason.
fn fallback_lane(
    ctx: &BurnCtx,
    principal: &fitshc::vm::fitshc::Principal,
    tests: &fitshc::vm::fitshc::TopLevelTests,
    bs: &fitshc::vm::fitshc::state::BurnSources,
    unbound_placeholders: &[&String],
    policy: &chain_policy::ChainPolicy,
) -> Result<LaneOutcome, String> {
    let missing = || {
        unbound_placeholders
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    if ctx.require_burn {
        return Err(format!(
            "burn '{}': --require-burn: value-less const(s) [{}] carry no \
             binding — the recompile fallback is refused, no artifact ships",
            ctx.spec,
            missing()
        ));
    }
    let (bytes, script_face) = recompile_fallback(
        ctx.source,
        ctx.file_path,
        ctx.fcfg,
        ctx.cfg_t,
        ctx.chain_consts,
        ctx.chain_addrs,
        ctx.debug_flavor,
        ctx.unit_name,
        ctx.strict,
        policy,
    )?;
    let manifest = script_face.as_ref().map(script_manifest);
    // fsr/c9d review P3: this fallback face used to carry the empty-hash
    // placeholder record (the B1 fix only covered the zero-hit arm). The
    // record gets the REAL template face hashes and the reason.
    let (template_sha, reloc_sha) = template_face_hashes(principal, tests, bs)?;
    let record = fitshc::burn_wire::BurnRecord {
        unit: ctx.spec.to_string(),
        template_sha256: template_sha,
        relocation_sha256: reloc_sha,
        source_sha256: String::new(),
        bindings: Vec::new(),
        output_sha256: String::new(),
        recompiled: true,
        reason: Some(format!(
            "value-less const(s) [{}] carry no binding — served by a full recompile",
            missing()
        )),
    };
    eprintln!(
        "fitshc: warning: burn '{}': value-less const(s) [{}] carry no binding — \
         the artifact comes from a FULL RECOMPILE (the directed error follows if it \
         cannot take real values)",
        ctx.spec,
        missing()
    );
    Ok(LaneOutcome {
        artifact_bytes: bytes,
        manifest,
        record: Some(record),
        recompiled: true,
    })
}

/// The lockscript lane of the ONE burn law: the plan face's slots, the
/// shared gates, then `burn_lockscript_bindings`.
fn lockscript_lane(
    ctx: &BurnCtx,
    tests: &fitshc::vm::fitshc::TopLevelTests,
    bs: &fitshc::vm::fitshc::state::BurnSources,
    policy: &chain_policy::ChainPolicy,
) -> Result<LaneOutcome, String> {
    let script_t = tests
        .lockscripts
        .iter()
        .find(|s| s.name == ctx.unit_name)
        .ok_or_else(|| format!("lockscript '{}' missing after compile", ctx.unit_name))?;
    let plan = fitshc::burn_wire::build_lockscript_burn_plan(script_t, bs)
        .map_err(|e| format!("burn relocation table: {e}"))?;
    let value_slot_names: Vec<String> = plan.consts.iter().map(|c| c.name.clone()).collect();
    let addr_slot_names: Vec<String> = plan.lib_slots.iter().map(|s| s.name.clone()).collect();
    // fsr/c9d review D5: --require-burn makes an unmatched binding a
    // hard error (the burn names ONE unit — a name that hits no slot
    // is a typo, not another unit's business).
    gate_unmatched(ctx, &value_slot_names, &addr_slot_names)?;
    // The unified unbound-address-slot law (fsr/c9d): a name-only
    // slot carries NO source default (`default_addr: None`) — the
    // chain must provide a binding or no instance ships. D1(b): the
    // chain's Address VALUES count as coverage (the unified table
    // binds an address slot through the value road too). The SAME
    // gate face the contract lane runs, over the plan's lib slots.
    let unbound_slots: Vec<&str> = fitshc::burn_wire::unbound_addr_slot_names(
        plan.lib_slots
            .iter()
            .map(|s| (s.name.as_str(), s.default_addr.is_none())),
        ctx.chain_addrs,
        ctx.chain_consts,
    );
    if !unbound_slots.is_empty() {
        return Err(fitshc::burn_wire::unbound_addr_slot_error(
            ctx.spec,
            &unbound_slots,
        ));
    }
    // B1 (fsr/c9d): the zero-hit record face needs the REAL hashes —
    // computed here, before the bindings move into the burn law.
    let template_sha = fitshc::burn_wire::sha256_hex(
        &fitshc::vm::fitshc::lockscript::encode_lockscript_bytes(script_t),
    );
    let reloc_sha = fitshc::burn_wire::lockscript_plan_sha256(&plan);
    let mut scratch = std::collections::BTreeSet::new();
    match fitshc::burn_wire::burn_lockscript_bindings(
        ctx.spec,
        script_t,
        &plan,
        &[],
        &[],
        ctx.chain_consts,
        ctx.chain_addrs,
        &mut scratch,
        policy,
    ) {
        fitshc::burn_wire::BurnOutcome::Burned { artifact, record } => {
            refuse_pristine_template(ctx, record.is_some())?;
            let manifest = script_manifest(&artifact);
            let outcome_record =
                record.or_else(|| Some(zero_hit_record(ctx.spec, &template_sha, &reloc_sha)));
            Ok(LaneOutcome {
                artifact_bytes: fitshc::vm::fitshc::lockscript::encode_lockscript_bytes(&artifact),
                manifest: Some(manifest),
                record: outcome_record,
                recompiled: false,
            })
        }
        fitshc::burn_wire::BurnOutcome::Recompile { reason, record } => {
            recompile_lane_face(ctx, &reason, record, true, policy)
        }
        fitshc::burn_wire::BurnOutcome::Invalid { reason } => {
            Err(format!("burn '{}': invalid binding: {reason}", ctx.spec))
        }
    }
}

/// The contract lane of the ONE burn law: the relocation table's slots, the
/// shared gates, then `burn_contract_bindings`.
fn contract_lane(
    ctx: &BurnCtx,
    tests: &fitshc::vm::fitshc::TopLevelTests,
    bs: &fitshc::vm::fitshc::state::BurnSources,
    policy: &chain_policy::ChainPolicy,
) -> Result<LaneOutcome, String> {
    let sto_t = tests
        .contracts
        .iter()
        .find(|(n, _)| n == ctx.unit_name)
        .map(|(_, c)| c.clone())
        .ok_or_else(|| format!("contract '{}' missing after compile", ctx.unit_name))?
        .into_sto();
    let rel = fitshc::burn_wire::build_burn_relocation(ctx.unit_name, &sto_t, bs, &bs.unclaimed)
        .map_err(|e| format!("burn relocation table: {e}"))?;
    let value_slot_names: Vec<String> = rel.slots.iter().map(|s| s.name.clone()).collect();
    let addr_slot_names: Vec<String> = rel
        .template
        .addrs
        .iter()
        .map(|a| a.name.clone())
        .collect::<Vec<_>>();
    // fsr/c9d review D5: --require-burn makes an unmatched binding a
    // hard error (the contract lane's law, one gate over both lanes).
    gate_unmatched(ctx, &value_slot_names, &addr_slot_names)?;
    // The unified unbound-address-slot law (fsr/c9d), now over the
    // table's OWN default_addr face: a name-only slot
    // has no source default — the chain must bind it or no instance
    // ships; an inline slot keeps its source default, a bound name
    // is covered. D1(b): the chain's Address VALUES count as
    // coverage (the unified table binds an address slot through the
    // value road too). (Was the parse-level `unresolved_addrs`
    // list; the table face is the self-describing authority.)
    let unbound_slots: Vec<&str> = fitshc::burn_wire::unbound_addr_slot_names(
        rel.template
            .addrs
            .iter()
            .map(|a| (a.name.as_str(), a.default_addr.is_none())),
        ctx.chain_addrs,
        ctx.chain_consts,
    );
    if !unbound_slots.is_empty() {
        return Err(fitshc::burn_wire::unbound_addr_slot_error(
            ctx.spec,
            &unbound_slots,
        ));
    }
    // B1 (fsr/c9d): real hashes for the zero-hit record face.
    let template_sha = fitshc::burn_wire::sha256_hex(&sto_t.encode());
    let reloc_sha = fitshc::burn_wire::relocation_sha256(&rel);
    let mut scratch = std::collections::BTreeSet::new();
    match fitshc::burn_wire::burn_contract_bindings(
        ctx.spec,
        &sto_t,
        &rel,
        &[],
        &[],
        ctx.chain_consts,
        ctx.chain_addrs,
        &mut scratch,
        policy,
    ) {
        fitshc::burn_wire::BurnOutcome::Burned { artifact, record } => {
            refuse_pristine_template(ctx, record.is_some())?;
            let outcome_record =
                record.or_else(|| Some(zero_hit_record(ctx.spec, &template_sha, &reloc_sha)));
            Ok(LaneOutcome {
                artifact_bytes: artifact.encode(),
                manifest: None,
                record: outcome_record,
                recompiled: false,
            })
        }
        fitshc::burn_wire::BurnOutcome::Recompile { reason, record } => {
            recompile_lane_face(ctx, &reason, record, false, policy)
        }
        fitshc::burn_wire::BurnOutcome::Invalid { reason } => {
            Err(format!("burn '{}': invalid binding: {reason}", ctx.spec))
        }
    }
}

/// The stdout report of a committed burn (the wording is pinned: the Burn
/// face line, the record lock line, the bindings list, the Generated paths).
#[allow(clippy::too_many_arguments)]
fn print_burn_report(
    spec: &str,
    is_lockscript: bool,
    flavor_dir: &Path,
    record: &fitshc::burn_wire::BurnRecord,
    artifact_bytes: &[u8],
    recompiled_face: bool,
    manifest: Option<&(String, Vec<u8>)>,
) {
    let artifact_name = if is_lockscript {
        format!("{spec}.lockscript")
    } else {
        format!("{spec}.code")
    };
    println!(
        "Burn: '{spec}' — {} ({} bytes)",
        if recompiled_face {
            "artifact served by a FULL RECOMPILE (the bindings did not burn)"
        } else if record.bindings.is_empty() {
            "no binding hit this unit — the artifact is the pristine template"
        } else {
            "bindings burned into the template"
        },
        artifact_bytes.len()
    );
    println!("Burn record: {}", record.lock_line());
    if !record.bindings.is_empty() {
        let list: Vec<String> = record
            .bindings
            .iter()
            .map(|(n, v)| format!("{n}={v}"))
            .collect();
        println!("Bindings: {}", list.join(", "));
    }
    println!("Generated: {}/{}", flavor_dir.display(), artifact_name);
    println!("Generated: {}/{}.burn.json", flavor_dir.display(), spec);
    if let Some((addr, _)) = manifest {
        println!(
            "Generated: {}/{}.lockscript.json",
            flavor_dir.display(),
            spec
        );
        println!(
            "Generated: {}/{}.lockscript.json",
            flavor_dir.display(),
            addr
        );
    }
}

/// The recompile fallback's own compile: the STRICT build channel with the
/// real binding chain baked (the burn stays comparable to the recompile byte
/// for byte either way — the differential law). D3 ruling (2026-12-07):
/// the fallback must never be a sim/placeholder compile — a name-only address
/// slot the chain cannot cover is a directed compile error, not a placeholder
/// instance. A value-less const still unbound answers the directed "no
/// override provides one" error here (placeholder_missing_consts is off).
#[allow(clippy::too_many_arguments)]
fn recompile_fallback(
    source: &str,
    path: &Path,
    _fcfg: &FitshToml,
    cfg_t: &BuildConfig,
    chain_consts: &[(String, fitshc::vm::fitshc::ConstOverride)],
    chain_addrs: &[(String, Address)],
    _debug_flavor: bool,
    unit_name: &str,
    _strict: bool,
    policy: &chain_policy::ChainPolicy,
) -> Result<(Vec<u8>, Option<fitshc::vm::fitshc::CompiledLockscript>), String> {
    let cfg = BuildConfig {
        const_overrides: chain_consts.to_vec(),
        addr_overrides: chain_addrs.to_vec(),
        placeholder_missing_consts: false,
        sim_addrlist: false,
        ..cfg_t.clone()
    };
    let ((_, _, _, _, tests), _fc) =
        fitshc::compile_fitsh_with_calcs_flavor(source, path, &cfg, policy)?;
    let tests = &tests;
    let principal = select_unit(tests, Some(unit_name))?;
    if principal.is_lockscript() {
        let script = tests
            .lockscripts
            .iter()
            .find(|s| s.name == principal.name())
            .ok_or_else(|| format!("lockscript '{}' missing after compile", unit_name))?;
        Ok((
            fitshc::vm::fitshc::lockscript::encode_lockscript_bytes(script),
            Some(script.clone()),
        ))
    } else {
        let contract = tests
            .contracts
            .iter()
            .find(|(n, _)| n == principal.name())
            .map(|(_, c)| c.clone())
            .ok_or_else(|| format!("contract '{}' missing after compile", unit_name))?;
        Ok((contract.into_sto().encode(), None))
    }
}

/// The zero-hit record face (fsr/c9d): bindings went through the burn law
/// but none hit this unit's slots — the artifact is the pristine template.
/// The record carries the REAL template/relocation hashes (the empty-hash
/// placeholder used to panic the lock-line printer after the artifact had
/// already been committed).
fn zero_hit_record(
    spec: &str,
    template_sha: &str,
    reloc_sha: &str,
) -> fitshc::burn_wire::BurnRecord {
    fitshc::burn_wire::BurnRecord {
        unit: spec.to_string(),
        template_sha256: template_sha.to_string(),
        relocation_sha256: reloc_sha.to_string(),
        source_sha256: String::new(),
        bindings: Vec::new(),
        output_sha256: template_sha.to_string(),
        recompiled: false,
        reason: None,
    }
}

/// The template face's REAL hashes for a record assembled outside the burn
/// law (fsr/c9d review P3: the unbound-placeholder fallback face). Same
/// hashes the lanes' zero-hit records carry — the template compile + its
/// relocation table/plan.
fn template_face_hashes(
    principal: &fitshc::vm::fitshc::Principal,
    tests: &fitshc::vm::fitshc::TopLevelTests,
    bs: &fitshc::vm::fitshc::state::BurnSources,
) -> Result<(String, String), String> {
    if principal.is_lockscript() {
        let script_t = tests
            .lockscripts
            .iter()
            .find(|s| s.name == principal.name())
            .ok_or_else(|| format!("lockscript '{}' missing after compile", principal.name()))?;
        let plan = fitshc::burn_wire::build_lockscript_burn_plan(script_t, bs)
            .map_err(|e| format!("burn relocation table: {e}"))?;
        Ok((
            fitshc::burn_wire::sha256_hex(
                &fitshc::vm::fitshc::lockscript::encode_lockscript_bytes(script_t),
            ),
            fitshc::burn_wire::lockscript_plan_sha256(&plan),
        ))
    } else {
        let sto_t = tests
            .contracts
            .iter()
            .find(|(n, _)| n == principal.name())
            .map(|(_, c)| c.clone())
            .ok_or_else(|| format!("contract '{}' missing after compile", principal.name()))?
            .into_sto();
        let rel =
            fitshc::burn_wire::build_burn_relocation(principal.name(), &sto_t, bs, &bs.unclaimed)
                .map_err(|e| format!("burn relocation table: {e}"))?;
        Ok((
            fitshc::burn_wire::sha256_hex(&sto_t.encode()),
            fitshc::burn_wire::relocation_sha256(&rel),
        ))
    }
}
