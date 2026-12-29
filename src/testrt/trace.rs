//! Render VM observations with source positions and function names. Resolve
//! a selector first, then a code identity, then show a hexadecimal fallback.
use super::{ReceiptRecord, RevertedNote, backend::name_or_addr_merged};
use crate::{runner::AssertMap, testrt_front::PreparedStep, txbuild::Names};
use field::Address;
use std::path::{Path, PathBuf};

/// Selector collision records: when different function names hash to the same 4-byte `FnSign`, keep the first and record
/// (graceful degradation, no panic, in the spirit of the contract).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SignCollision {
    pub(super) sign: [u8; 4],
    pub(super) kept: String,
    pub(super) skipped: String,
}

/// Test-side two-tier function-name index (sourcemap + code_id):
/// - `by_sign`: the 4-byte selector computed from a declared function name via `crate::vm::calc_func_sign` → function name (tier-1 lookup);
/// - `by_code_id`: bytecode SHA3-256 of a deployed Bytecode function → function name (tier-2 fallback);
/// - `collisions`: selector collision records (keep the first, skip later same-selector/different-name items).
#[derive(Default, Debug, Clone)]
pub(super) struct FnNameIndex {
    pub(super) by_sign: std::collections::HashMap<[u8; 4], String>,
    pub(super) by_code_id: std::collections::HashMap<[u8; 32], String>,
    pub(super) collisions: Vec<SignCollision>,
}

impl FnNameIndex {
    /// Register a `selector → function name` mapping; when the same selector hits a different function name, keep the first and record a collision.
    pub(super) fn register_sign(&mut self, sign: [u8; 4], name: String) {
        match self.by_sign.entry(sign) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(name);
            }
            std::collections::hash_map::Entry::Occupied(existing) => {
                if existing.get() != &name {
                    let already = self
                        .collisions
                        .iter()
                        .any(|c| c.sign == sign && c.skipped == name);
                    if !already {
                        self.collisions.push(SignCollision {
                            sign,
                            kept: existing.get().clone(),
                            skipped: name,
                        });
                    }
                }
            }
        }
    }

    /// Compute `calc_func_sign(name)` from the declared function name and write it into the sourcemap.
    pub(super) fn register_name(&mut self, name: String) {
        let sign = crate::vm::calc_func_sign(&name);
        self.register_sign(sign, name);
    }

    /// Two-tier name lookup: `sign` (tier 1) > `code_id` (tier 2).
    pub(super) fn resolve(&self, sign: Option<[u8; 4]>, code_id: &[u8; 32]) -> Option<&str> {
        sign.and_then(|s| self.by_sign.get(&s))
            .or_else(|| self.by_code_id.get(code_id))
            .map(String::as_str)
    }

    /// Collect all `function` declarations from a FitSH source text and register them into `by_sign`.
    pub(super) fn harvest_source(&mut self, text: &str, policy: &chain_policy::ChainPolicy) {
        if let Ok(decls) = crate::vm::fitshc::collect_func_decls(text, policy) {
            for decl in decls {
                self.register_name(decl.name);
            }
        }
    }

    /// Collect the `code_id → function name` mapping of Bytecode functions from a deployed contract's `ContractSto`.
    pub(super) fn index_sto(&mut self, sto: &crate::vm::contract::ContractSto) {
        for func in sto.userfuncs.iter() {
            let Ok(pkg) = crate::vm::CodePkg::try_from(&func.code_stuff) else {
                continue;
            };
            let Ok(ctype) = pkg.code_type() else {
                continue;
            };
            if ctype != crate::vm::CodeType::Bytecode {
                continue;
            }
            let code_id = sys::calculate_hash(&pkg.data);
            if let Some(name) = self.by_sign.get(&func.sign.0) {
                self.by_code_id
                    .entry(code_id)
                    .or_insert_with(|| name.clone());
            }
        }
    }
}

/// One located line of the path, the  shape with a two-space
/// indent: `  <keyword><pad><site><pad>pc <n>` (keyword field 13, site
/// field 17, with at least one space before `pc` when `site` is 17+ chars).
/// A site without a position (a degraded hop, see `render_call_path`) renders
/// `pc ?`.
fn push_path_line(out: &mut String, keyword: &str, site: &str, pc: Option<u32>) {
    out.push_str("  ");
    out.push_str(&format!("{keyword:<13}"));
    if site.len() >= 17 {
        out.push_str(site);
        out.push(' ');
    } else {
        out.push_str(&format!("{site:<17}"));
    }
    match pc {
        Some(pc) => out.push_str(&format!("pc {pc}")),
        None => out.push_str("pc ?"),
    }
    out.push('\n');
}

/// The label of one located site, three-tier fallback:
/// 1. `sign → name` (`Contract.function`), covering both IR and Bytecode frames;
/// 2. `code_id → name` (`Contract.function`), fallback for sign-less Bytecode frames;
/// 3. `Contract code 0x<16 hex>` when neither resolves.
/// Non-contract frames (submitting body / orchestration root) stay `main call body`.
pub(super) fn path_site_label(
    contract: Option<Address>,
    sign: Option<[u8; 4]>,
    code_id: [u8; 32],
    render_names: &[(String, Address)],
    fn_names: &FnNameIndex,
) -> String {
    let base = contract.map(|a| name_or_addr_merged(&a, render_names));
    match (base, fn_names.resolve(sign, &code_id)) {
        (Some(name), Some(fname)) => format!("{name}.{fname}"),
        (Some(name), None) => format!("{name} code 0x{}", &hex::encode(code_id)[..16]),
        (None, _) => "main call body".to_string(),
    }
}

/// The `via` label of an outer failure-chain hop: the entry kind plus, for
/// contract entries, the target. `EntryKind` is not re-exported from `vm`
/// (W1-C product — import-only for W2 agents), so the derived Debug form
/// (the stable variant spelling) drives the label; an unknown future
/// variant degrades to a bare `entry`. For `Abst`, the first frame's `sign`
/// is tried before falling back to `code_id`.
pub(super) fn path_hop_label(
    hop: &crate::vm::diag::EntryHop,
    render_names: &[(String, Address)],
    fn_names: &FnNameIndex,
) -> String {
    match format!("{:?}", hop.entry).as_str() {
        "Main" => "main call body".to_string(),
        "P2sh" => "p2sh entry".to_string(),
        "Abst" => {
            let target = hop
                .contract
                .map(|a| name_or_addr_merged(&a, render_names))
                .unwrap_or_else(|| "?".to_string());
            match hop
                .frames
                .first()
                .and_then(|f| fn_names.resolve(f.sign, &f.code_id))
            {
                Some(fname) => format!("call {target}.{fname}"),
                None => format!("call {target}"),
            }
        }
        _ => "entry".to_string(),
    }
}

/// Render the call path of a failed VM entry ( result 3):
///
/// ```text
///   at           Inner.need       pc 21
///   called from  main call body   pc 58
/// ```
///
/// Layout over the observation (–§4.5): `at` = the trap's own
/// instruction position (`trap.pc`); when no trap exists (OOG / arithmetic
/// / rejected return), the deepest recorded frame takes the `at` slot.
/// Within the innermost hop, the trap's own frame is skipped (the trap line
/// already carries it — borrowing that frame's `sign` for the `at` label,
/// while the frame's pc is the resume cursor one byte past the same
/// instruction) and the remaining frames render `called from` (top first).
/// Outer hops render their deepest frame as `via` and any deeper frames as
/// `called from`. A hop without frames (a rejected-return entry records no
/// frames — W1-C implementation note 5) renders as a bare `via <entry>`
/// line without a pc. An empty observation (no trap, no chain) renders
/// nothing.
pub(super) fn render_call_path(
    obs: &crate::vm::diag::ExitObservation,
    render_names: &[(String, Address)],
    fn_names: &FnNameIndex,
) -> String {
    let site = |contract: Option<Address>, sign: Option<[u8; 4]>, code_id: [u8; 32]| {
        path_site_label(contract, sign, code_id, render_names, fn_names)
    };
    let mut out = String::new();
    // `at`: the trap's own instruction position; a trap-free failure (OOG /
    // arithmetic / rejected return) puts the innermost hop's deepest frame
    // in the slot instead.
    if let Some(trap) = &obs.trap {
        // TrapObservation itself carries no sign (D13 only extends FrameSite); under the Full tier
        // the innermost skip-first frame is the same frame as the trap, so borrow its sign for the tier-1 `sign → name` resolution.
        let trap_sign = obs
            .chain
            .first()
            .and_then(|h| h.frames.first())
            .filter(|f| f.code_id == trap.code_id && f.contract == trap.contract)
            .and_then(|f| f.sign);
        push_path_line(
            &mut out,
            "at",
            &site(trap.contract, trap_sign, trap.code_id),
            Some(trap.pc),
        );
    }
    for (idx, hop) in obs.chain.iter().enumerate() {
        let mut skip = 0usize;
        if idx == 0 {
            if let Some(trap) = &obs.trap {
                // The innermost hop's deepest frame duplicates the trap site
                // (same frame; its pc is the resume cursor one byte past the
                // same instruction) — skip it there, keep it everywhere else.
                if hop
                    .frames
                    .first()
                    .is_some_and(|f| f.code_id == trap.code_id && f.contract == trap.contract)
                {
                    skip = 1;
                }
            } else if let Some(first) = hop.frames.first() {
                push_path_line(
                    &mut out,
                    "at",
                    &site(first.contract, first.sign, first.code_id),
                    Some(first.pc),
                );
                skip = 1;
            }
        }
        for (fi, frame) in hop.frames.iter().enumerate().skip(skip) {
            let keyword = if idx > 0 && fi == 0 {
                "via"
            } else {
                "called from"
            };
            push_path_line(
                &mut out,
                keyword,
                &site(frame.contract, frame.sign, frame.code_id),
                Some(frame.pc),
            );
        }
        // A degraded hop (a rejected-return entry records no frames — W1-C
        // implementation note 5) renders as a bare `via <entry>` line
        // without a pc; an innermost hop without frames contributes nothing
        // (the report text is the whole story).
        if idx > 0 && hop.frames.is_empty() {
            let label = path_hop_label(hop, render_names, fn_names);
            push_path_line(&mut out, "via", &label, None);
        }
    }
    out
}

/// Append a non-empty call path to the end of the error report with a single newline (avoiding a double blank line or a trailing extra newline).
fn append_rendered_path(out: &mut String, path: &str) {
    let trimmed = path.trim_end_matches('\n');
    if trimmed.is_empty() {
        return;
    }
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(trimmed);
}

/// Render one `[testrt] reverted:` receipt-failure hint: the first line stays verbatim,
/// and if the receipt carries `ExitObservation` and the call path is non-empty, append it on a new line.
pub(super) fn render_reverted_note(
    note: &RevertedNote,
    render_names: &[(String, Address)],
    fn_names: &FnNameIndex,
) -> String {
    let mut out = format!("  [testrt] reverted: {}", note.text);
    if let Some(obs) = &note.obs {
        let path = render_call_path(obs, render_names, fn_names);
        append_rendered_path(&mut out, &path);
    }
    out
}

/// Render a test-root failure report (used by `RootReport.failure`, JSON, and JUnit; never enters the lock):
/// 1. the assert location line (file/line/assert text) or the original error text stays verbatim;
/// 2. if the root VM carries `ExitObservation`, append the root call path;
/// 3. if during the test there is a failed-tx receipt carrying `ExitObservation` (e.g. a tx in a positive test unexpectedly reverts
///    and makes `assert r["ok"]` fail), append the error and full call path of the most recent failed receipt, in the same shape as the root report.
pub(super) fn render_root_failure_report(
    raw_err: &str,
    assertions: &AssertMap,
    root_obs: Option<&crate::vm::diag::ExitObservation>,
    failed_receipt: Option<&ReceiptRecord>,
    render_names: &[(String, Address)],
    fn_names: &FnNameIndex,
) -> String {
    let mut report = assertions.render(raw_err, root_obs);
    if let Some(obs) = root_obs {
        let path = render_call_path(obs, render_names, fn_names);
        append_rendered_path(&mut report, &path);
    }
    if let Some(rec) = failed_receipt
        && let Some(obs) = &rec.obs
    {
        let path = render_call_path(obs, render_names, fn_names);
        let trimmed = path.trim_end_matches('\n');
        if !trimmed.is_empty() {
            if !report.ends_with('\n') {
                report.push('\n');
            }
            match rec.error.as_deref() {
                Some(text) if !text.is_empty() => {
                    report.push_str(&format!("receipt failed: {text}\n"));
                }
                _ => {
                    report.push_str("receipt failed:\n");
                }
            }
            report.push_str(trimmed);
        }
    }
    report
}

/// Render the call path for a single failed-tx receipt (reused by `fitshc call`/`gas` and prelude deploy failures).
/// Return an empty string when there is no observation or the call path is empty.
pub fn render_receipt_call_path(
    obs: &crate::vm::diag::ExitObservation,
    entry_file: Option<&str>,
    steps: &[PreparedStep],
    names: &Names,
    sto_of: &dyn Fn(&Address) -> Option<crate::vm::contract::ContractSto>,
) -> String {
    let fn_names = build_fn_name_index_for_steps(entry_file, steps, &[obs], sto_of, &names.policy);
    let mut render_names: Vec<(String, Address)> = Vec::new();
    for (name, addr) in &names.contracts {
        render_names.push((name.clone(), *addr));
    }
    for (name, acc) in &names.accounts {
        render_names.push((name.clone(), names.policy.account_address(*acc.address())));
    }
    render_call_path(obs, &render_names, &fn_names)
        .trim_end_matches('\n')
        .to_string()
}

/// The TEST-side two-tier function-name index (`by_sign` + `by_code_id`).
/// Built lazily — only when a root fails or a verbose receipt fails — in one
/// pass over the test-side sources (the VM provides positions/selectors, no
/// names — D13):
///
/// 1. selector → name (`by_sign`): the entry file's own `function`
///    declarations plus every prelude/runtime deploy's resolved source text
///    (`crate::vm::fitshc::collect_func_decls`), hashed with `calc_func_sign`;
///    selector collisions keep the first name and record the collision;
/// 2. code identity → name (`by_code_id`): the deployed contracts' stored
///    objects (prelude deploys + fork `ContractSto` for runtime deploys),
///    Bytecode-typed functions only, as the tier-2 fallback for sign-less
///    frames.
pub(super) fn build_fn_name_index(
    sec: &crate::testrt_front::PreparedSection,
    file: &str,
    runtime_sources: &[PathBuf],
    observations: &[&crate::vm::diag::ExitObservation],
    sto_of: &dyn Fn(&Address) -> Option<crate::vm::contract::ContractSto>,
    policy: &chain_policy::ChainPolicy,
) -> FnNameIndex {
    let mut index = FnNameIndex::default();
    let mut seen_paths: Vec<PathBuf> = Vec::new();
    let mut harvest_path = |path: &Path| {
        if seen_paths.iter().any(|p| p == path) {
            return;
        }
        seen_paths.push(path.to_path_buf());
        if let Ok(text) = std::fs::read_to_string(path) {
            index.harvest_source(&text, policy);
        }
    };
    let entry = Path::new(file);
    harvest_path(entry);
    let dir = entry
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    for dep in sec.deploy_steps() {
        // `.code` loads have no source text (binary artifacts — no names).
        if dep.code.is_some() {
            continue;
        }
        if let Some(path) = &dep.source_path {
            harvest_path(path);
        } else if let Ok(path) = crate::testrt_front::resolve_deploy_source_in(
            &dep.name,
            &dir,
            entry,
            &sec.entry_contracts,
            policy,
        ) {
            harvest_path(&path);
        }
    }
    for path in runtime_sources {
        harvest_path(path);
    }
    for dep in sec.deploy_steps() {
        if let Some(sto) = dep.sto() {
            index.index_sto(sto);
        }
    }
    // Runtime deploys (`test.deploy` / `.code` loads): reached through the
    // contract addresses the observations actually name — one fork lookup
    // per address, never a whole-disk scan.
    let mut seen_addrs: Vec<Address> = Vec::new();
    for obs in observations {
        for addr in observation_contracts(obs) {
            if seen_addrs.contains(&addr) {
                continue;
            }
            seen_addrs.push(addr);
            if let Some(sto) = sto_of(&addr) {
                index.index_sto(&sto);
            }
        }
    }
    index
}

/// Two-tier function-name index construction for non-`PreparedSection` scenarios (`fitshc call`/`gas` and prelude deploy failures),
/// on the same basis as `build_fn_name_index`.
fn build_fn_name_index_for_steps(
    entry_file: Option<&str>,
    steps: &[PreparedStep],
    observations: &[&crate::vm::diag::ExitObservation],
    sto_of: &dyn Fn(&Address) -> Option<crate::vm::contract::ContractSto>,
    policy: &chain_policy::ChainPolicy,
) -> FnNameIndex {
    let mut index = FnNameIndex::default();
    let mut seen_paths: Vec<PathBuf> = Vec::new();
    let mut harvest_path = |path: &Path| {
        if seen_paths.iter().any(|p| p == path) {
            return;
        }
        seen_paths.push(path.to_path_buf());
        if let Ok(text) = std::fs::read_to_string(path) {
            index.harvest_source(&text, policy);
        }
    };
    if let Some(file) = entry_file {
        harvest_path(Path::new(file));
    }
    for dep in steps {
        if dep.code.is_some() {
            continue;
        }
        if let Some(path) = &dep.source_path {
            harvest_path(path);
        }
    }
    for dep in steps {
        if let Some(sto) = dep.sto() {
            index.index_sto(sto);
        }
    }
    let mut seen_addrs: Vec<Address> = Vec::new();
    for obs in observations {
        for addr in observation_contracts(obs) {
            if seen_addrs.contains(&addr) {
                continue;
            }
            seen_addrs.push(addr);
            if let Some(sto) = sto_of(&addr) {
                index.index_sto(&sto);
            }
        }
    }
    index
}

/// Collect every contract address the observation names (trap site, hop
/// targets, frame contracts) — the lookup universe for the runtime-deploy
/// index pass.
fn observation_contracts(obs: &crate::vm::diag::ExitObservation) -> Vec<Address> {
    let mut out: Vec<Address> = Vec::new();
    let mut push = |a: Option<Address>| {
        if let Some(a) = a
            && !out.contains(&a)
        {
            out.push(a);
        }
    };
    if let Some(trap) = &obs.trap {
        push(trap.contract);
    }
    for hop in &obs.chain {
        push(hop.contract);
        for frame in &hop.frames {
            push(frame.contract);
        }
    }
    out
}
