//! The run backend: `TestRtHost` construction and the run submitter (the
//! two-level materialization), `run_test_file` / `run_root`, the report and
//! option types, the selector parsing and the compile memoization.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::vm::action::P2SHScriptProve;
use crate::vm::{Bytecode, Value};
use field::{Address, Amount, Decode};

use crate::lockfile::{LockEntry, LockFile, LockHeader};
use crate::plan::{DEFAULT_BASE_TIMESTAMP, DEFAULT_GAS_MAX};
use crate::runner::{ChangeRecord, ExecChain, Receipt, TestOutcome, print_receipt_logs};
use crate::simexec::SimExec;
use crate::testrt_front::{
    self, BackfillScope, DeployCounters, MAIN_LIB_SLOT, PreparedSection, TEST_LIB_SLOT,
    compile_deploy_source, resolve_deploy_source, resolve_deploy_source_in,
};
use crate::txbuild::{self, Names};

use super::dispatch::{deploy_receipt_value, receipt_items, receipt_value};
use super::guards::GuardConfig;
use super::hooks::HookSigns;
use super::locks::compare_or_bless_lock;
use super::trace::{
    FnNameIndex, build_fn_name_index, render_reverted_note, render_root_failure_report,
};
use super::{Modifiers, ReceiptRecord, RevertedNote, TestRtHost, UpdatePayload};

// ---------------------------------------------------------------------------
/// Resolve aliases in caller, state, then declaration order. First match wins.
pub fn name_or_addr_merged(addr: &Address, render_names: &[(String, Address)]) -> String {
    for (name, candidate) in render_names {
        if candidate == addr {
            return name.clone();
        }
    }
    addr.to_readable()
}

/// The retired step-DSL runner's change-record line shapes, kept byte-identical
/// here with lookup by merge order.
fn record_change_merged(
    change: &ChangeRecord,
    entry: &mut LockEntry,
    render_names: &[(String, Address)],
) {
    match change {
        ChangeRecord::Hac { who, from, to } => entry.change(
            "hac",
            &name_or_addr_merged(who, render_names),
            &crate::runner::render_amount(from),
            &crate::runner::render_amount(to),
        ),
        ChangeRecord::Sat { who, from, to } => entry.change(
            "sat",
            &name_or_addr_merged(who, render_names),
            &from.to_string(),
            &to.to_string(),
        ),
        ChangeRecord::Hacd { who, from, to } => entry.change(
            "hacd",
            &name_or_addr_merged(who, render_names),
            &format!("[{}]", from.join(", ")),
            &format!("[{}]", to.join(", ")),
        ),
        ChangeRecord::Asset {
            who,
            serial,
            from,
            to,
        } => entry.change_asset(
            &name_or_addr_merged(who, render_names),
            &serial.to_string(),
            &crate::runner::render_amount(from),
            &crate::runner::render_amount(to),
        ),
        ChangeRecord::Storage {
            contract,
            key,
            from,
            to,
        } => entry.change_storage(
            &name_or_addr_merged(contract, render_names),
            &crate::runner::render_key(key),
            &crate::runner::render_value(from),
            &crate::runner::render_value(to),
        ),
        ChangeRecord::Edition { contract, from, to } => entry.change(
            "edition",
            &name_or_addr_merged(contract, render_names),
            &from.to_string(),
            &to.to_string(),
        ),
    }
}

// argv ABI lives in `argv_abi` (pack / unpack / burn_nodes).
pub(super) use super::argv_abi::burn_prologue;

/// runtime submit addrlist — `[by, contracts..., signers..., scriptmh, from/to]`.
/// The `contracts` slice is the same order `maincall_libs` projected at
/// compile time (CALLEXT slot indices).
pub(super) fn project_addrlist(
    by: Address,
    contracts: &[Address],
    signers: &[String],
    names: &Names,
    p2sh_proves: &[(Address, P2SHScriptProve)],
    transfers_before: &[txbuild::TransferSpec],
    transfers_after: &[txbuild::TransferSpec],
) -> Result<Vec<Address>, String> {
    let mut addrs = vec![by];
    for addr in contracts {
        if !addrs.contains(addr) {
            addrs.push(*addr);
        }
    }
    for s in signers {
        let Some(addr) = names.addr_of(s) else {
            return Err(format!("unknown signer '{s}'"));
        };
        if !addrs.contains(&addr) {
            addrs.push(addr);
        }
    }
    for (scriptmh, _) in p2sh_proves {
        if !addrs.contains(scriptmh) {
            addrs.push(*scriptmh);
        }
    }
    for spec in transfers_before.iter().chain(transfers_after.iter()) {
        if let Some(from) = spec.from_addr()
            && !addrs.contains(from)
        {
            addrs.push(*from);
        }
        let to = spec.to();
        if !addrs.contains(to) {
            addrs.push(*to);
        }
    }
    Ok(addrs)
}

/// expand the orchestration addrlist to cover the highest user lib
/// slot; 254/255 stay off the table (external seam).
pub(super) fn project_host_lib_table(sec: &PreparedSection, root: &str) -> Vec<Address> {
    let Some(root_p) = sec.roots.iter().find(|r| r.name == root) else {
        return vec![sec.names.policy.account_address([0; Address::SIZE])];
    };
    let mut max_slot = 0u8;
    for (n, sl) in &root_p.libs {
        if *sl == TEST_LIB_SLOT || *sl == MAIN_LIB_SLOT || n == "__main__" {
            continue;
        }
        max_slot = max_slot.max(*sl);
    }
    let mut table =
        vec![sec.names.policy.account_address([0; Address::SIZE]); usize::from(max_slot) + 1];
    for (n, sl) in &root_p.libs {
        if *sl == TEST_LIB_SLOT || *sl == MAIN_LIB_SLOT || n == "__main__" {
            continue;
        }
        if let Some(addr) = sec.names.addr_of(n) {
            table[usize::from(*sl)] = addr;
        }
    }
    table
}

impl<'a> TestRtHost<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        chain: SimExec,
        names: &'a Names,
        section: &'a PreparedSection,
        deploy_nonces: DeployCounters,
        default_by: String,
        fee: Amount,
        guards: GuardConfig,
        debug_mode: bool,
        verbose: bool,
        test_id: String,
        file: String,
    ) -> Result<Self, String> {
        // lib_table is projected inside the host (expansion), not a
        // caller-supplied parameter. Root name is the trailing `::name` of
        // test_id (`section::root`).
        let root_name = test_id
            .rsplit_once("::")
            .map(|(_, r)| r)
            .unwrap_or(&test_id);
        let lib_table = project_host_lib_table(section, root_name);
        let height = chain.height();
        Ok(TestRtHost {
            chain,
            lib_table,
            root_exit: None,
            names,
            section,
            deploy_nonces,
            runtime_deploys: std::collections::BTreeMap::new(),
            // the prepared deploys' effective binding
            // tables seed the reuse map (`test.update` reads it).
            recorded_bindings: section
                .deploy_steps()
                .map(|d| (d.name.clone(), d.bindings.clone()))
                .collect(),
            hooks: HookSigns::new(),
            mods: Modifiers::default(),
            default_by,
            fee,
            guards,
            dispatch_count: 0,
            debug_mode,
            verbose,
            json_out: false,
            file,
            test_id,
            segments: Vec::new(),
            pending_settings: Vec::new(),
            pending_advance_changes: Vec::new(),
            height_base: height,
            reverted_notes: Vec::new(),
            runtime_sources: Vec::new(),
            seen_logs: Vec::new(),
            receipt_history: Vec::new(),
            last_submitted_codes: Vec::new(),
        })
    }

    fn record_runtime_source(&mut self, path: PathBuf) {
        if !self.runtime_sources.contains(&path) {
            self.runtime_sources.push(path);
        }
    }

    pub fn height_base(&self) -> u64 {
        self.height_base
    }

    /// O3 (spec B6/§2.4): the orchestration VM's consuming read — the most
    /// recent failed outermost entry of the test ROOT itself (the root body
    /// runs on the host's own VM through `crate::vm::main_call`, whose SandboxMain
    /// entry skips the zero-value check but still traps). Must be read after
    /// `run_root` returned and before the next outermost entry ;
    /// each root owns a fresh host + VM, so there is no cross-root race.
    /// `None` = the root never failed an entry, or the read already happened
    /// (consume-once). A downcast miss degrades to `None` (I8 — the frozen
    /// text paths never depend on the structure).
    pub(super) fn take_root_exit_obs(&mut self) -> Option<crate::vm::diag::ExitObservation> {
        self.root_exit.take()
    }

    /// route the live output surface to stderr
    /// (`--json`: stdout carries only the report document).
    pub fn set_json_out(&mut self, on: bool) {
        self.json_out = on;
    }

    /// The live output surface: stdout in plain mode, stderr under `--json`.
    pub(super) fn live_print(&self, line: &str) {
        if self.json_out {
            eprintln!("{line}");
        } else {
            println!("{line}");
        }
    }

    /// Take the raw failed-receipt record from this root's buffer (so `run_test_file` reuses the same sourcemap rendering).
    fn drain_reverted_note_records(&mut self) -> Vec<RevertedNote> {
        std::mem::take(&mut self.reverted_notes)
    }

    /// the root's buffered `[testrt] reverted:` notes (empty
    /// unless a receipt failed and the run is not in debug mode). When a
    /// receipt carries a structured exit observation, the rendered call path
    /// appends after the verbatim header line.
    pub fn drain_reverted_notes(&mut self, policy: &chain_policy::ChainPolicy) -> Vec<String> {
        let notes = self.drain_reverted_note_records();
        if notes.is_empty() {
            return Vec::new();
        }
        let obs_refs: Vec<&crate::vm::diag::ExitObservation> =
            notes.iter().filter_map(|n| n.obs.as_ref()).collect();
        let fn_names = if obs_refs.is_empty() {
            FnNameIndex::default()
        } else {
            build_fn_name_index(
                self.section,
                &self.file,
                &self.runtime_sources,
                &obs_refs,
                &|addr| {
                    crate::vm::ContractAddress::from_addr(*addr, policy)
                        .ok()
                        .and_then(|c| self.chain.contract_sto(&c).ok().flatten())
                },
                policy,
            )
        };
        notes
            .iter()
            .map(|n| render_reverted_note(n, &self.section.render_names, &fn_names))
            .collect()
    }

    pub(super) fn fault(&self, msg: &str) -> sys::Error {
        sys::Error::fault(format!("{}: {msg}", self.test_id))
    }

    /// Address → account name (prelude accounts + caller only; : plus
    /// world-layer passless anchors — the name resolves, the signing-time
    /// fault then fires at submission via `txbuild::Names::account`, decision 5).
    pub(super) fn account_name_of_addr(&self, addr: &Address) -> Result<String, String> {
        for (name, acc) in &self.names.accounts {
            if self.names.policy.account_address(*acc.address()) == *addr {
                return Ok(name.clone());
            }
        }
        for (name, a) in &self.names.passless {
            if a == addr {
                return Ok(name.clone());
            }
        }
        Err(format!(
            "address {} is not a declared account (test.by/signers take prelude \
             account addresses)",
            addr.to_readable()
        ))
    }

    /// Force-clear the draft (§3.4.5 / REFACTOR §1.B.6: every test starts
    /// from a blank draft — the host is per-test — and the test tail keeps
    /// the explicit clear; `test.new_tx()` is the in-test face of the same
    /// reset).
    pub fn clear_modifiers(&mut self) {
        self.mods = Modifiers::default();
    }

    // ---- segments & lock bookkeeping  ----

    /// Append one segment entry; the FIRST segment absorbs the pending
    /// pre-segment settings and advance reward changes (old setup law).
    fn push_segment(&mut self) {
        let is_first = self.segments.is_empty();
        let mut fold_settings = Vec::new();
        let mut fold_changes = Vec::new();
        if is_first {
            fold_settings = std::mem::take(&mut self.pending_settings);
            fold_changes = std::mem::take(&mut self.pending_advance_changes);
        }
        self.segments.push(LockEntry::new(self.test_id.clone()));
        let render_names = &self.section.render_names;
        let entry = self.segments.last_mut().unwrap();
        for line in fold_settings {
            entry.push(line);
        }
        for change in &fold_changes {
            record_change_merged(change, entry, render_names);
        }
    }

    pub(super) fn push_setting_line(&mut self, line: String) {
        if let Some(entry) = self.segments.first_mut() {
            entry.push(line);
        } else {
            self.pending_settings.push(line);
        }
    }

    fn record_receipt(
        &mut self,
        receipt: &Receipt,
        map: &Value,
        policy: &chain_policy::ChainPolicy,
    ) {
        // / C-3: a failed submission's receipt text is locked too — it is
        // exactly what the test observes as `r[1]`. `None` on a passing
        // receipt, so positive segments never grow a `revert` line.
        let revert_text = if receipt.ok {
            None
        } else {
            Some(receipt.error.clone().unwrap_or_default())
        };
        if let Some(text) = &revert_text {
            // Failed submits are expected (negative tests assert r["ok"]); the
            // neutral error text is buffered per root: a green
            // run's stderr stays clean, the buffer flushes only when the
            // root ultimately fails. `--verbose` prints live (observational
            // surface). Wording and print point shared by main submits and
            // test.deploy (REFACTOR landing point 2).
            let note = RevertedNote {
                text: text.clone(),
                obs: receipt.exit_obs.clone(),
            };
            if self.verbose {
                let fn_names = match &note.obs {
                    Some(obs) => build_fn_name_index(
                        self.section,
                        &self.file,
                        &self.runtime_sources,
                        &[obs],
                        &|addr| {
                            crate::vm::ContractAddress::from_addr(*addr, policy)
                                .ok()
                                .and_then(|c| self.chain.contract_sto(&c).ok().flatten())
                        },
                        policy,
                    ),
                    None => FnNameIndex::default(),
                };
                eprintln!(
                    "{}",
                    render_reverted_note(&note, &self.section.render_names, &fn_names)
                );
            } else {
                self.reverted_notes.push(note);
            }
        }
        if self.verbose {
            print_receipt_logs(receipt, self.names);
        }
        // keep raw logs (failed-tx logs included) for expect_log.
        self.seen_logs.extend(receipt.logs.iter().cloned());
        // pair the receipt's RETURN VALUE (the status map the root
        // observed from `main.*()` / `test.update*()` — C7) with its logs.
        // Deploy receipts add the new address under the map's `address` key
        // (`pack_deploy_receipt`), so receipt-scoped `test.expect_log`
        // matches a deploy receipt by its six status items.
        let items = receipt_items(receipt);
        // pair the items with the logs AND the structured exit
        // observation (failed txs of non-Off VMs only; `Receipt.exit_obs` is
        // already success-dropped by `convert_receipt`). Lock rendering above
        // is untouched — `exit_obs` has no path into `LockEntry::lines`.
        self.receipt_history.push(ReceiptRecord {
            identity: Some(map.clone()),
            stage: receipt
                .failure
                .as_ref()
                .map(|failure| failure.stage.as_str()),
            items,
            logs: receipt.logs.clone(),
            error: revert_text.clone(),
            obs: receipt.exit_obs.clone(),
        });
        let log_lines: Vec<String> = receipt
            .logs
            .iter()
            .map(|log| {
                format!(
                    "log {} {}",
                    name_or_addr_merged(&log.emitter, &self.section.render_names),
                    log.parts.join(" ")
                )
            })
            .collect();
        self.push_segment();
        let render_names = &self.section.render_names;
        let entry = self.segments.last_mut().unwrap();
        entry.gas(
            receipt.gas_compute,
            receipt.gas_resource,
            receipt.gas_storage,
        );
        if !receipt.ok {
            entry.push(format!(
                "failure = {}",
                super::diagnostic::failure_key(receipt)
            ));
        }
        for line in &log_lines {
            entry.push(line.clone());
        }
        for change in &receipt.changes {
            record_change_merged(change, entry, render_names);
        }
    }

    /// Record one deploy segment: the receipt lines plus the execution
    /// height — the frozen track's deploy-step law (DEF-TESTRT-2,
    /// `execute_deploy_step`: `entry.height(chain.height())` last, revert
    /// failures included). Call/run segments carry no height line; advance
    /// records its own.
    fn record_deploy_receipt(
        &mut self,
        receipt: &Receipt,
        map: &Value,
        policy: &chain_policy::ChainPolicy,
    ) {
        self.record_receipt(receipt, map, policy);
        let h = self.chain.height();
        if let Some(entry) = self.segments.last_mut() {
            entry.push(format!("height {h}"));
        }
    }

    // ---- the run submitter (§3.4.4, two-level materialization) ----

    /// Submit one maincall transaction through the `main` slot (REFACTOR
    /// §1.A.4): the dispatch reverse-looks the selector up in the section's
    /// maincall set and lands here. The envelope is a PURE READ of the
    /// draft : by = draft `by` or the default-by table, gas = draft
    /// gas or 17, signers/message/blob as accumulated.
    pub(super) fn submit_run(
        &mut self,
        name: &str,
        args: Vec<Value>,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        // The draft form's law: a pure READ of the envelope draft .
        let mods = self.mods.clone();
        self.submit_run_with(name, args, &mods, policy)
    }

    /// [`Self::submit_run`] with an explicit envelope — the F8.10 inline
    /// `test.submit` primitive passes its own (draft-fallback) envelope here,
    /// the draft form passes the live draft. Behavior is shared: the draft
    /// form is exactly this function with `mods = &self.mods.clone()`.
    pub(super) fn submit_run_with(
        &mut self,
        name: &str,
        args: Vec<Value>,
        mods: &Modifiers,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        let template = match self.section.maincalls.get(name) {
            Some(t) => t,
            None => return Err(self.fault(&format!("main.{name}: not a maincall of this section"))),
        };
        if args.len() != template.params.len() {
            return Err(self.fault(&format!(
                "main.{name}(..): {} arguments but the maincall declares {}",
                args.len(),
                template.params.len()
            )));
        }
        //  (one materialization path): a parameterized template always
        // burns the argv in front of its param prelude — constant and
        // variable arguments take the SAME path and submit the SAME bytes.
        // Zero-parameter templates carry no prelude — their codes submit
        // as-is.
        let codes = if template.params.is_empty() {
            template.codes.clone()
        } else {
            match burn_prologue(&args, &template.params) {
                Ok(mut prologue) => {
                    prologue.extend_from_slice(&template.codes);
                    prologue
                }
                Err(e) => return Err(self.fault(&format!("main.{name}: {e}"))),
            }
        };
        self.submit_tx(
            &format!("main.{name}"),
            codes,
            &template.contracts,
            mods,
            policy,
        )
    }

    /// Envelope-only submit: prove + transfers, no user-written maincall.
    /// The builder still needs a maincall slot, so an empty `END` is inserted.
    pub(super) fn submit_envelope_only(
        &mut self,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        let mods = self.mods.clone();
        self.submit_tx("submit()", vec![Bytecode::END as u8], &[], &mods, policy)
    }

    fn submit_tx(
        &mut self,
        label: &str,
        codes: Vec<u8>,
        contracts: &[Address],
        mods: &Modifiers,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        self.last_submitted_codes = codes.clone();
        let by = mods.by.clone().unwrap_or_else(|| self.default_by.clone());
        let by_addr = match self.names.addr_of(&by) {
            Some(a) => a,
            None => return Err(self.fault(&format!("{label}: unknown account '{by}'"))),
        };
        // compile-time CALLEXT slots and runtime addrlist share this
        // projection (contracts order from maincall_libs).
        let addrs = project_addrlist(
            by_addr,
            contracts,
            &mods.signers,
            self.names,
            &mods.p2sh_proves,
            &mods.transfers_before,
            &mods.transfers_after,
        )
        .map_err(|e| self.fault(&format!("{label}: {e}")))?;
        let t = self.chain.alloc_timestamp();
        let fee = mods.fee.clone().unwrap_or_else(|| self.fee.clone());
        let proves: Vec<P2SHScriptProve> =
            mods.p2sh_proves.iter().map(|(_, p)| p.clone()).collect();
        let tx = match txbuild::build_call_tx(
            self.names,
            &by,
            &mods.signers,
            mods.gas.unwrap_or(DEFAULT_GAS_MAX),
            &fee,
            &mods.messages,
            &mods.blobs,
            &proves,
            &mods.transfers_before,
            &mods.transfers_after,
            codes,
            addrs,
            t,
        ) {
            Ok(tx) => tx,
            Err(e) => return Err(self.fault(&format!("{label}: {e}"))),
        };
        let receipt = self.chain.execute_tx(tx);
        let map = receipt_value(&receipt);
        self.record_receipt(&receipt, &map, policy);
        Ok(map)
    }
}

impl<'a> TestRtHost<'a> {
    /// `test.deploy`: submit one contract deploy (the behavior-side sibling
    /// of the prelude production; by-name source resolution). REFACTOR
    /// §1.B.7: a PURE READ of the envelope draft — same standing as a main
    /// submit, nothing consumed.
    ///
    ///  (the one address law): the nonce/address is drawn from this
    /// root's counter stream AT SUBMIT TIME, in execution order — the
    /// stream seeds from the section's post-prelude counters, so in-test
    /// deploys continue the prelude sequence deterministically and every
    /// root starts from the same seed (fork isolation). Receipt = the
    /// status map + the new address under `address`.
    pub(super) fn submit_deploy(
        &mut self,
        name: &str,
        construct: &[u8],
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        // unified draft snapshot (same shape as submit_run / envelope).
        let snap = self.mods.clone();
        let by = snap.by.clone().unwrap_or_else(|| self.default_by.clone());
        let by_addr = match self.names.addr_of(&by) {
            Some(a) => a,
            None => return Err(self.fault(&format!("test.deploy: unknown account '{by}'"))),
        };
        let dir = Path::new(&self.file)
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        // same-file deploy — the entry file's own contract blocks
        // resolve to the entry file (before the sibling by-name fallback).
        let entry = Path::new(&self.file);
        let path = match resolve_deploy_source_in(
            name,
            &dir,
            entry,
            &self.section.entry_contracts,
            policy,
        ) {
            Ok(p) => p,
            Err(e) => return Err(self.fault(&format!("test.deploy: {e}"))),
        };
        let same_file = path == entry;
        let ext = path
            .extension()
            .map(|e| e.to_string_lossy().to_string())
            .unwrap_or_default();
        // `.code` source: a silent load (no transaction, no Construct — the
        // frozen track's `DeployTarget::Code` law), synthetic empty receipt.
        if ext == "code" {
            let bytes = match std::fs::read(&path) {
                Ok(b) => b,
                Err(e) => {
                    return Err(
                        self.fault(&format!("test.deploy: reading {}: {e}", path.display()))
                    );
                }
            };
            let addr = self.deploy_nonces.next_deploy_addr(&by_addr, policy)?;
            if let Err(e) = self.chain.load_code(&addr, &bytes) {
                return Err(self.fault(&format!("test.deploy '{name}': {e}")));
            }
            self.runtime_deploys.insert(name.to_string(), addr);
            let receipt = Receipt {
                tx_id: Default::default(),
                ok: true,
                error: None,
                reverted: false,
                gas_compute: 0,
                gas_resource: 0,
                gas_storage: 0,
                successful_call_gas: Default::default(),
                logs: vec![],
                changes: vec![],
                failure: None,
                exit_obs: None,
            };
            return Ok(self.pack_deploy_receipt(&receipt, addr));
        }
        self.record_runtime_source(path.clone());
        // A runtime deploy carries no brace layer — it
        // reuses any earlier recorded table for the name and records its own
        // effective table for a later `test.update` reuse.
        let recorded = self
            .recorded_bindings
            .get(name)
            .cloned()
            .unwrap_or_default();
        let sto = {
            let scope = BackfillScope {
                prelude_bound: &self.section.runtime_bound,
                names: self.names,
                runtime_deploys: &self.runtime_deploys,
                addr_cli: &self.section.addr_cli,
                world_forms: &self.section.world_forms,
            };
            let counters = &mut self.deploy_nonces;
            match compile_deploy_source(
                &path,
                &by_addr,
                counters,
                &scope,
                self.debug_mode,
                same_file.then_some(name),
                self.section.assert_lines,
                self.section.require_as_assert,
                self.section.guard_level,
                self.section.const_overrides.clone(),
                recorded.clone(),
                policy,
            ) {
                Ok(s) => s,
                Err(e) => return Err(self.fault(&format!("test.deploy: {e}"))),
            }
        };
        let addr = self.deploy_nonces.next_deploy_addr(&by_addr, policy)?;
        let nonce_val = self.deploy_nonces.nonce_value(&by_addr);
        // the draft `fee` applies to test.deploy as well (one draft
        // law for every submit); unset falls back to the file default.
        let fee = snap.fee.clone().unwrap_or_else(|| self.fee.clone());
        let protocol_cost =
            crate::plan::estimate_deploy_cost(&sto, &fee, nonce_val, construct, policy);
        let t = self.chain.alloc_timestamp();
        let tx = match txbuild::build_deploy_tx(
            self.names,
            &by,
            snap.gas
                .map(u64::from)
                .unwrap_or(u64::from(DEFAULT_GAS_MAX)),
            &fee,
            protocol_cost,
            nonce_val as u32,
            construct.to_vec(),
            sto,
            t,
        ) {
            Ok(tx) => tx,
            Err(e) => return Err(self.fault(&format!("test.deploy '{name}': {e}"))),
        };
        let receipt = self.chain.execute_tx(tx);
        if receipt.ok {
            self.runtime_deploys.insert(name.to_string(), addr);
            // the deployed name's effective binding
            // table rides the reuse map (merge_bindings lives in the front).
            self.recorded_bindings.insert(
                name.to_string(),
                testrt_front::merge_bindings(&self.section.const_overrides, &recorded),
            );
        }
        let map = self.pack_deploy_receipt(&receipt, addr);
        self.record_deploy_receipt(&receipt, &map, policy);
        Ok(map)
    }

    ///  (N1): submit one `ContractUpdate` (kind 41).
    ///
    /// The target must be a live contract on this root's fork — its stored
    /// `ContractSto` is the diff base (and the revision source). The payload
    /// source compiles the sibling `<stem>.fitsh` / loads `<stem>.code`
    /// exactly like `test.deploy`, then derives the wire delta against the
    /// stored contract ([`txbuild::build_update_payload`]). The build product
    /// is the **full new contract object**; the payload on the wire is the
    /// diff, which is what makes Change-vs-Append classification observable.
    ///
    /// The transaction carries exactly one top action: update scope is
    /// `TOP_ONLY_CAN_WITH_GUARD`, so no transfer or second top action may
    /// ride along. The receipt is the standard status map; the edition change
    /// lands in the lock segment as `edition <name> <old> -> <new>`.
    pub(super) fn submit_update(
        &mut self,
        name: &str,
        target: Address,
        payload: UpdatePayload,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Value, sys::Error> {
        // unified draft snapshot.
        let snap = self.mods.clone();
        let caddr = crate::vm::ContractAddress::from_addr(target, policy)
            .map_err(|e| self.fault(&format!("test.update '{name}': {e}")))?;
        let by = snap.by.clone().unwrap_or_else(|| self.default_by.clone());
        let by_addr = match self.names.addr_of(&by) {
            Some(a) => a,
            None => return Err(self.fault(&format!("test.update: unknown account '{by}'"))),
        };
        let old_sto = match self.chain.contract_sto(&caddr) {
            Ok(Some(sto)) => sto,
            Ok(None) => {
                return Err(self.fault(&format!(
                    "test.update '{name}': no contract at {}",
                    target.to_readable()
                )));
            }
            Err(e) => {
                return Err(self.fault(&format!(
                    "test.update '{name}': reading the stored contract: {e}"
                )));
            }
        };
        let next_rev = match old_sto.metas.revision.uint().checked_add(1) {
            Some(r) => r,
            None => {
                return Err(
                    self.fault(&format!("test.update '{name}': contract revision overflow"))
                );
            }
        };
        let edit = match payload {
            UpdatePayload::Source(stem) => {
                let new_sto = self.compile_update_source(name, &stem, &by_addr, policy)?;
                match txbuild::build_update_payload(&old_sto, &new_sto, next_rev) {
                    Ok(edit) => edit,
                    Err(e) => {
                        return Err(self.fault(&format!("test.update '{name}' from '{stem}': {e}")));
                    }
                }
            }
        };
        let fee = snap.fee.clone().unwrap_or_else(|| self.fee.clone());
        let protocol_cost = crate::plan::estimate_update_cost(&edit, target, &fee, policy);
        let t = self.chain.alloc_timestamp();
        let tx = match txbuild::build_update_tx(
            self.names,
            &by,
            snap.gas.unwrap_or(DEFAULT_GAS_MAX),
            &fee,
            protocol_cost,
            target,
            edit,
            t,
        ) {
            Ok(tx) => tx,
            Err(e) => return Err(self.fault(&format!("test.update '{name}': {e}"))),
        };
        let receipt = self.chain.execute_tx(tx);
        let map = receipt_value(&receipt);
        self.record_receipt(&receipt, &map, policy);
        Ok(map)
    }

    /// The new contract object behind a `test.update` source stem — exactly
    /// the `test.deploy` source law (`.fitsh` compile through the pass-2
    /// backfill, `.code` decode), so the delta base and the new object are
    /// both real wire objects.
    fn compile_update_source(
        &mut self,
        // the contract NAME the update targets — the
        // recorded-binding reuse key.
        name: &str,
        stem: &str,
        by_addr: &Address,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<crate::vm::contract::ContractSto, sys::Error> {
        let dir = Path::new(&self.file)
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let path = match resolve_deploy_source(stem, &dir, policy) {
            Ok(p) => p,
            Err(e) => return Err(self.fault(&format!("test.update: {e}"))),
        };
        let ext = path
            .extension()
            .map(|e| e.to_string_lossy().to_string())
            .unwrap_or_default();
        if ext == "code" {
            let bytes = match std::fs::read(&path) {
                Ok(b) => b,
                Err(e) => {
                    return Err(
                        self.fault(&format!("test.update: reading {}: {e}", path.display()))
                    );
                }
            };
            return match crate::vm::contract::ContractSto::decode(&bytes, policy.context()) {
                Ok((sto, used)) if used == bytes.len() => Ok(sto),
                Ok(_) => Err(self.fault(&format!(
                    "test.update: {} has trailing bytes",
                    path.display()
                ))),
                Err(e) => Err(self.fault(&format!(
                    "test.update: {} is not a ContractSto: {e}",
                    path.display()
                ))),
            };
        }
        self.record_runtime_source(path.clone());
        let scope = BackfillScope {
            prelude_bound: &self.section.runtime_bound,
            names: self.names,
            runtime_deploys: &self.runtime_deploys,
            addr_cli: &self.section.addr_cli,
            world_forms: &self.section.world_forms,
        };
        let debug_mode = self.debug_mode;
        let assert_lines = self.section.assert_lines;
        let counters = &mut self.deploy_nonces;
        // F8.11 × merge: the update source is never the entry file's
        // named contract block — `None` keeps the legacy single-contract
        // output. `assert_lines` follows the section.
        // the update reuses the target name's recorded
        // binding table (prepare braces or an earlier runtime deploy) on top
        // of the section chain — a recorded binding survives the revision.
        let recorded = self
            .recorded_bindings
            .get(name)
            .cloned()
            .unwrap_or_default();
        match compile_deploy_source(
            &path,
            by_addr,
            counters,
            &scope,
            debug_mode,
            None,
            assert_lines,
            self.section.require_as_assert,
            self.section.guard_level,
            self.section.const_overrides.clone(),
            recorded,
            policy,
        ) {
            Ok(sto) => Ok(sto),
            Err(e) => Err(self.fault(&format!("test.update: {e}"))),
        }
    }

    /// The deploy receipt shape: the status map plus the new address
    /// under the `address` key (the retired positional seventh item, `r[6]`).
    fn pack_deploy_receipt(&self, receipt: &Receipt, addr: Address) -> Value {
        deploy_receipt_value(receipt, addr)
    }

    /// `test.advance` (as revised by REFACTOR §1.B.5): push n empty
    /// blocks. The block author is the draft `by` only when explicitly set;
    /// otherwise the sim's fixed author (`by.unwrap_or(self.author)` — NOT
    /// the default-by table). The draft is PURELY READ — `by` survives the
    /// advance and every other field stays untouched (the old consume-`by`
    /// behavior is retired). Occupies a lock segment (height + coinbase
    /// rewards), unless no segment exists yet (pre-first-segment advances
    /// fold their reward changes into the first segment, the old setup law).
    pub(super) fn submit_advance(&mut self, blocks: u64, what: &str) -> Result<(), sys::Error> {
        // IA-TESTRT-02: the same block-count cap as the prelude advance
        // parse (guard-not-truncation, §3.4.8). The hook surface used to
        // take any n > 0 up to u64::MAX — a gigantic empty-block loop with
        // no backstop (huge `with_capacity` / hours of coinbase blocks).
        // Covers `test.advance` and the `test.advance_to` delta alike.
        if blocks > testrt_front::ADVANCE_BLOCKS_MAX {
            return Err(self.fault(&format!(
                "{what}: {blocks} blocks exceeds the advance cap \
                 {} (guard, not truncation)",
                testrt_front::ADVANCE_BLOCKS_MAX
            )));
        }
        let by_addr = self.mods.by.as_ref().and_then(|n| self.names.addr_of(n));
        match self.chain.advance(by_addr, blocks) {
            Ok((new_height, changes)) => {
                if self.segments.is_empty() {
                    self.pending_advance_changes.extend(changes);
                } else {
                    self.push_segment();
                    let render_names = &self.section.render_names;
                    let entry = self.segments.last_mut().unwrap();
                    entry.height(new_height);
                    for change in &changes {
                        record_change_merged(change, entry, render_names);
                    }
                }
                // height sync lives in Context::env().
                Ok(())
            }
            Err(e) => Err(self.fault(&format!("{what}: {e}"))),
        }
    }
}

// ---------------------------------------------------------------------------
// Deploy-source helpers: resolution/compile live in testrt_front (the
// prelude planner and the runtime hook share one law); the hook imports
// them from there.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Run driver
// ---------------------------------------------------------------------------

pub struct TestRtOptions {
    pub state: Option<PathBuf>,
    pub bless: bool,
    pub locked: bool,
    /// skip header height in lock compare.
    pub ignore_lock_height: bool,
    pub debug_mode: bool,
    pub guards: GuardConfig,
    /// root selectors — `section::root` items and `[a::b, c::d]`
    /// lists (positional arguments / list payloads, parsed by
    /// [`parse_selectors`]). Empty = run every root. The new-track law: each
    /// selected root runs on its own world fork (the retired list mode's
    /// shared-fork semantics is NOT resurrected).
    pub selectors: Vec<String>,
    /// `--json` routes the run's live output (test.log,
    /// print, root logs, `[ext]`) to stderr — stdout carries only the report
    /// document, which `cmd_test` renders once for the whole run.
    pub json: bool,
    /// `--bless --prune` — the old whole-write law (the lock holds
    /// exactly this run's output). Without `--prune`, a selector-scoped
    /// bless merges: the previous lock's unselected entries survive byte for
    /// byte.
    pub prune: bool,
    /// compile deployed contracts with `--assert-lines` — their
    /// `assert`/`abort` failures then report `require failed: <source line>`.
    /// Default off (contract artifacts byte-identical); the CLI resolves it
    /// from `--assert-lines` and fitsh.toml `[test] assert_lines`.
    pub assert_lines: bool,
    /// CHANGES  (ruling IV-3): the guard level the deployed artifacts are
    /// compiled at AND the lock header pins. C7 wired the flag: `fitshc
    /// test --guard-level` (CLI) > fitsh.toml `[test] guard_level` >
    /// compiler default L2. Levels are policy — the same source at
    /// different levels compiles to different artifacts (the corpus-level
    /// L0–L3 matrix pack lives on that law).
    pub guard_level: crate::vm::lang::syntax::GuardLevel,
    /// CLI `--require-as-assert` > fitsh.toml `[build] require_as_assert` > false.
    pub require_as_assert: bool,
    /// Live print of log()/reverted receipts (`--verbose`).
    pub verbose: bool,
    /// PLAN §value level 4: CLI `--addr` / `--const` (the highest override
    /// layer; state.json is level 3, the layered fitsh.toml level 2).
    pub cli: crate::testrt_front::RunOverrides,
}

/// T1 : one test root as it appears in a
/// [`FileReport`].
#[derive(Debug)]
pub struct RootReport {
    /// `section::root` (the lock id's base form).
    pub id: String,
    pub ok: bool,
    /// Failure text; `None` = passed.
    pub failure: Option<String>,
    /// Wall-clock duration in milliseconds.
    pub time_ms: u128,
}

/// T1 : one file's run report — the unit `cmd_test`
/// renders (plain text / JSON / JUnit) and derives the exit code from.
/// `run_test_file` returns this instead of a `Result` and prints no summary:
/// the whole run's output is rendered once, in one place.
#[derive(Debug)]
pub struct FileReport {
    /// The entry file as given.
    pub file: String,
    /// Per-root outcomes in execution order.
    pub roots: Vec<RootReport>,
    pub passed: usize,
    pub failed: usize,
    /// Lock mismatch detail lines (one string per `lockfile::compare`
    /// problem).
    pub lock_mismatches: Vec<String>,
    /// File-level error: the run never produced comparable results (state
    /// read, prepare, selector, prelude deploy, lock IO). `Some` = the file
    /// failed as a whole — a report-level `<error>` case, never a silent
    /// skip.
    pub error: Option<String>,
    /// The flavor-scoped lock file this run compares against (or wrote).
    pub lock_path: PathBuf,
    /// `--bless` wrote the lock file.
    pub lock_written: bool,
    /// T7 : on a bless, the number of FAILED roots
    /// whose entries were withheld (a failed root never blesses; the old
    /// lock's entries for those bases survive unless `--prune`). The plain
    /// summary notes the count; the exit code stays non-zero via the root
    /// failures themselves. Zero on every non-bless run.
    pub not_blessed: usize,
    /// Whole-file wall clock in milliseconds (plain `finished in` line,
    /// JUnit suite time).
    pub elapsed_ms: u128,
    /// contract name → readable address collected from this run's
    /// deploys (for `--emit-addr` / `--write-addr`). Empty on prepare failure.
    pub contract_addrs: std::collections::BTreeMap<String, String>,
}

impl FileReport {
    /// exit-code rule: any root failure, lock mismatch or file-level
    /// error fails the file.
    pub fn ok(&self) -> bool {
        self.error.is_none() && self.failed == 0 && self.lock_mismatches.is_empty()
    }
}

/// One parsed selector: `(section, root)`.
type Selector = (String, String);

/// parse the positional selector arguments. Supported forms:
/// `section::root` and `[a::b, c::d]` (whitespace-tolerant, brackets strip
/// the whole item). Anything else is an explicit error — an unrecognized
/// selector never silently degrades to a full run.
pub(super) fn parse_selectors(raw: &[String]) -> Result<Vec<Selector>, String> {
    let mut out: Vec<Selector> = Vec::new();
    for r in raw {
        let spec = r.trim();
        let items: Vec<&str> = match (spec.starts_with('['), spec.ends_with(']')) {
            (true, true) => spec[1..spec.len() - 1].split(',').collect(),
            // Bracket imbalance is an explicit error, never a literal name.
            (true, false) | (false, true) => {
                return Err(format!(
                    "selector '{spec}' is not supported — write `section::root` or a \
                     `[a::b, c::d]` list (a selector never silently runs everything)"
                ));
            }
            (false, false) => vec![spec],
        };
        for item in items {
            let one = item.trim();
            let (sec, root) = one.split_once("::").ok_or_else(|| {
                format!(
                    "selector '{one}' is not supported — write `section::root` or a \
                     `[a::b, c::d]` list (a selector never silently runs everything)"
                )
            })?;
            if sec.is_empty() || root.is_empty() || root.contains("::") {
                return Err(format!(
                    "selector '{one}' is not supported — write `section::root`"
                ));
            }
            if !out.iter().any(|(s, n)| s == sec && n == root) {
                out.push((sec.to_string(), root.to_string()));
            }
        }
    }
    Ok(out)
}

/// The base id of a lock entry: `section::root` from `section::root#3`.
pub(super) fn entry_base_id(id: &str) -> &str {
    id.rsplit_once('#').map(|(b, _)| b).unwrap_or(id)
}

// ---------------------------------------------------------------------------
// T7 : compile memoization — a bypass cache over
// `compile_fitsh_tests_with_calcs` for the test runtime's compile points
// (`prepare_file_in_flavor`, `collect_sections`, the deploy planners and
// the runtime deploy hook). Independent wrapper layer: callers swap the
// callee, signatures stay stable.
// ---------------------------------------------------------------------------

/// Cache key: (path, source hash, `assert_lines`, `require_as_assert`,
/// address overrides, `const_overrides`, `addr_overrides` of the config) —
/// the plan's (path, debug_mode, assert_lines, require_as_assert, address
/// overrides) with proven-adjusted details:
///
/// - `debug_flavor` is deliberately absent. Every call site compiles in
///   TESTS mode (`addr_overrides = Some`), and there the compiler runs BOTH
///   flavors regardless of the flag (`compile_fitsh_calcs_inner` picks
///   `flavor = None` when overrides are present, fitshc/src/lib.rs) — the
///   flag cannot change the result.
/// - The source hash rides along as a correctness guard: a test that
///   rewrites the same scratch path with different content must not be
///   served a stale compile.
/// - PLAN §value: the EFFECTIVE `const_overrides` and the config's
///   `addr_overrides` are part of the key. Before the CLI/state override
///   layers these were pure functions of the file's directory (covered by
///   the path component); with `--const` / `--addr` / state.json entries
///   they vary per RUN, so two `--state` (or flag) variants of one source
///   must not share a cache entry.
///
/// - wire-B: the key SPLITS into the template face and the
///   instance face. A TEMPLATE key carries `const_overrides == []` and
///   `placeholder_missing_consts == true` — every binding set of one source
///   shares that one cached template compile, and the burn wiring applies
///   each binding set to it (the instance never enters this cache: burning
///   is a pure byte patch over the template). An INSTANCE face (the
///   recompile fallback) carries the real `const_overrides` with the flag
///   off — exactly the pre-split key shape. The flag is what keeps the two
///   faces from ever crossing: a template compile bakes placeholder consts,
///   an instance compile bakes real values, and the bytes differ.
#[derive(PartialEq, Eq, Hash)]
struct CompileKey {
    policy: chain_policy::ChainPolicy,
    path: PathBuf,
    source: u64,
    assert_lines: bool,
    require_as_assert: bool,
    /// C4 / C7: levels are policy — the same source at different
    /// levels compiles to different artifacts, so two runs on one thread
    /// (`--guard-level` variants) must never share a cache entry.
    guard_level: crate::vm::lang::syntax::GuardLevel,
    overrides: Vec<(String, Vec<u8>)>,
    const_overrides: Vec<(String, Vec<u8>)>,
    addr_overrides: Vec<(String, Vec<u8>)>,
    /// the template-compile switch — see the split
    /// doc above.
    placeholder_missing_consts: bool,
    /// fsr/c9d review D3: the placeholder-address face — a sim (template)
    /// compile bakes placeholder library addresses, a non-sim compile
    /// resolves them; the bytes differ, so the faces must not share a key.
    sim_addrlist: bool,
}

thread_local! {
    /// Compiles finished in this thread. `cmd_test` runs files serially;
    /// parallel test binaries each have their own thread — the compile is
    /// pure, so a per-thread cache is correctness-neutral, only sharing.
    static COMPILE_CACHE: std::cell::RefCell<
        std::collections::HashMap<CompileKey, Arc<crate::TestsCompile>>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
}

/// Memoized `crate::compile_fitsh_tests_with_calcs`: the same (path, source,
/// flags, overrides) compiles once per thread. The compile is pure
/// (warnings ride the result, nothing is printed),
/// so serving a cached result changes no output byte. Errors are not cached
///a failing compile retries and reports identically.
pub(crate) fn compile_fitsh_tests_cached(
    source: &str,
    fitsh_path: &Path,
    cfg: &crate::BuildConfig,
    addr_overrides: &[(String, Address)],
    policy: &chain_policy::ChainPolicy,
) -> Result<Arc<crate::TestsCompile>, String> {
    use std::hash::Hasher;
    let key = CompileKey {
        policy: policy.clone(),
        path: fitsh_path.to_path_buf(),
        source: {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            h.write(source.as_bytes());
            h.finish()
        },
        assert_lines: cfg.assert_lines,
        require_as_assert: cfg.require_as_assert,
        guard_level: cfg.guard_level,
        overrides: addr_overrides
            .iter()
            .map(|(n, a)| (n.clone(), a.as_bytes().to_vec()))
            .collect(),
        const_overrides: cfg
            .const_overrides
            .iter()
            .map(|(n, o)| (n.clone(), o.key_bytes()))
            .collect(),
        addr_overrides: cfg
            .addr_overrides
            .iter()
            .map(|(n, a)| (n.clone(), a.as_bytes().to_vec()))
            .collect(),
        placeholder_missing_consts: cfg.placeholder_missing_consts,
        sim_addrlist: cfg.sim_addrlist,
    };
    if let Some(hit) = COMPILE_CACHE.with(|c| c.borrow_mut().get(&key).cloned()) {
        return Ok(hit);
    }
    // P1 exception: the value never crosses threads (thread_local cache,
    // single-threaded test runner); Arc is used only for its cheap clone
    // semantics — switching to Rc would change the return type and ripple
    // through callers.
    #[allow(clippy::arc_with_non_send_sync)]
    let compiled = Arc::new(crate::compile_fitsh_tests_with_calcs(
        source,
        fitsh_path,
        cfg,
        addr_overrides,
        policy,
    )?);
    COMPILE_CACHE.with(|c| {
        c.borrow_mut().insert(key, compiled.clone());
    });
    Ok(compiled)
}

/// One file-run's preparation phase: the state.json read, the flavor-scoped
/// file prepare, the selector resolution and the lint surface. `Err` = the
/// file-level error text for the report.
struct PreparedRun {
    /// The entry file as given (the report's `file` field).
    file: String,
    prepared: testrt_front::PreparedFile,
    /// `Some(bases)` = selector-scoped run (the `section::root` ids).
    selected_bases: Option<std::collections::BTreeSet<String>>,
}

fn prepare_run(
    entry: &Path,
    opts: &TestRtOptions,
    policy: &chain_policy::ChainPolicy,
) -> Result<PreparedRun, String> {
    let file = entry.display().to_string();
    let state_text = match &opts.state {
        Some(p) => match std::fs::read_to_string(p) {
            Ok(text) => text,
            Err(e) => return Err(format!("reading {}: {e}", p.display())),
        },
        None => "{}".to_string(),
    };
    // the unmatched-binding sweep brackets the file
    // (begin clears; report runs after the roots, in `run_test_file`).
    testrt_front::binding_sweep_begin();
    // the run's flavor follows --debug — deployed contracts
    // carry the debug artifact (debug function halves) there.
    let prepared = match testrt_front::prepare_file_in_flavor(
        entry,
        &state_text,
        opts.debug_mode,
        opts.assert_lines,
        opts.require_as_assert,
        // C4 / C7: the run's guard level — the entry file, every
        // deployed source and the runtime deploys compile at it; the lock
        // header pins the same value.
        opts.guard_level,
        &opts.cli,
        policy,
    ) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };

    // selectors name `section::root` pairs. Unknown roots are an
    // explicit error; a non-empty selection runs only the named roots (each
    // on its own fork, the new-track per-root world law).
    let selection = match parse_selectors(&opts.selectors) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let selected_bases: Option<std::collections::BTreeSet<String>> = if selection.is_empty() {
        None
    } else {
        let mut known = std::collections::BTreeSet::new();
        for sec in &prepared.sections {
            for root in &sec.roots {
                known.insert(format!("{}::{}", sec.section, root.name));
            }
        }
        for (s, n) in &selection {
            let id = format!("{s}::{n}");
            if !known.contains(&id) {
                let all: Vec<&String> = known.iter().collect();
                return Err(format!(
                    "selector '{id}': no such root in this file (available: {})",
                    all.iter()
                        .map(|r| r.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
        }
        Some(selection.iter().map(|(s, n)| format!("{s}::{n}")).collect())
    };

    // Lint surface: cross-old-step splice reports (never gate).
    for sec in &prepared.sections {
        for lint in &sec.lints {
            eprintln!(
                "[lint] {}: root '{}' — {}",
                sec.section, lint.root, lint.message
            );
        }
    }

    Ok(PreparedRun {
        file,
        prepared,
        selected_bases,
    })
}

/// The per-section execution phase: for every section with selected roots —
/// build the section's base executor at the height base, execute the
/// ordered prelude, then run each selected root on its own fork. Returns
/// the per-root outcomes parallel to their wall-clock timings. `Err` = a
/// file-level failure (base build / prelude execution).
fn run_sections(
    run: &PreparedRun,
    opts: &TestRtOptions,
    policy: &chain_policy::ChainPolicy,
) -> Result<(Vec<TestOutcome>, Vec<u128>), String> {
    let mut all_outcomes: Vec<TestOutcome> = Vec::new();
    // per-root elapsed milliseconds, parallel to `all_outcomes`.
    let mut all_timings_ms: Vec<u128> = Vec::new();

    for sec in run.prepared.sections.iter() {
        // restrict the section to the selected roots; a section
        // with no selection runs nothing (its prelude never executes).
        let roots_to_run: Vec<&testrt_front::PreparedRoot> = sec
            .roots
            .iter()
            .filter(|r| match &run.selected_bases {
                None => true,
                Some(bases) => bases.contains(&format!("{}::{}", sec.section, r.name)),
            })
            .collect();
        if roots_to_run.is_empty() {
            continue;
        }
        // Prelude : state.json world + the ordered prelude steps as
        // real transactions/writes (deploys, `.code` loads,
        // balances, storages and advances IN SOURCE ORDER through the
        // shared executor). Setup effects never enter per-test locks
        // (§3.4.7 — old-track law: their effect is absorbed in the first
        // step's starting balances).
        //
        //  (BUILD-TEST-PLAN §10.4, k = deploy count): height
        // base. H = state.json height, k = the blocks the prelude consumes —
        // now just its deploy TRANSACTIONS (a `.code` load is a silent env
        // write and occupies no block; the declaration-area advance retired,
        // so `test.advance` inside a root consumes blocks at ROOT time, not
        // in k). The world is written at B = H.saturating_sub(k + 1); the
        // prelude activity lands at B+1 ..= B+k == H−k ..= H−1; every root's
        // fork continues from H−1, so the first test block executes AT H
        // (monotonic heights, no fork rewind) and `test.height()` starts at
        // H−1. H < k+1 gives B = 0 (no state.json is the same shape with
        // H = 0). The lock header's `height` stays H.
        let state_height = run.prepared.state.height;
        // IA-TESTRT-02: the fold and `k + 1` stay saturating (arithmetic
        // backstop; a huge k would overflow the `k + 1` add in debug).
        let k = sec
            .prelude_steps
            .iter()
            .fold(0u64, |acc, d| acc.saturating_add(d.code.is_none() as u64));
        let base_height = state_height.saturating_sub(k.saturating_add(1));
        let mut exec = match SimExec::from_state_json_at(
            Some(&run.prepared.state_text),
            &sec.state_names,
            base_height,
            policy,
        ) {
            Ok(e) => e,
            Err(e) => return Err(e),
        };
        if opts.debug_mode {
            exec.set_debug_logs(true);
        }
        {
            if let Err(e) = testrt_front::execute_prelude(
                &mut exec,
                &sec.prelude_steps,
                &sec.names,
                &run.prepared.fee,
                false,
            ) {
                return Err(format!("{}: {e}", run.file));
            }
        }

        for root in roots_to_run {
            let (outcome, root_ms) = match run_one_root(run, sec, root, &exec, opts, policy) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            all_outcomes.push(outcome);
            all_timings_ms.push(root_ms);
        }
    }

    Ok((all_outcomes, all_timings_ms))
}

/// One selected root, end to end (the inner loop of [`run_sections`]):
/// fork the section executor, construct the root's [`TestRtHost`], run the
/// orchestration body, assemble the lock entries (settings-only absorption,
/// the `#N` law) and the report outcome. Returns the outcome paired with
/// its wall-clock milliseconds. `Err` = a file-level failure (host
/// construction).
fn run_one_root(
    run: &PreparedRun,
    sec: &testrt_front::PreparedSection,
    root: &testrt_front::PreparedRoot,
    exec: &SimExec,
    opts: &TestRtOptions,
    policy: &chain_policy::ChainPolicy,
) -> Result<(TestOutcome, u128), String> {
    let file = &run.file;
    let mut fork = exec.fork();
    // each root's fork restarts the shared timestamp counter at the
    // pinned base so root-visible stamps match the pre-unify sequence
    // (prelude already consumed stamps on the parent).
    fork.set_next_timestamp(DEFAULT_BASE_TIMESTAMP);
    // lib_table is projected inside TestRtHost::new (expansion).
    // every root seeds a fresh deploy-nonce stream from the
    // post-prelude counters (fork isolation).
    let host = TestRtHost::new(
        fork,
        &sec.names,
        sec,
        sec.deploy_nonces.clone(),
        // REFACTOR-LIST §3.5: default `by` = the three-level fallback's
        // terminal value (first in-section key-carrying binding → world
        // layer's first passphrase entry → caller).
        sec.default_by.clone(),
        run.prepared.fee.clone(),
        opts.guards.clone(),
        opts.debug_mode,
        opts.verbose,
        format!("{}::{}", sec.section, root.name),
        file.clone(),
    );
    let mut host = match host {
        Ok(h) => h,
        Err(e) => return Err(crate::testrt_front::with_prefix(file, e)),
    };
    // under `--json` the live surface (test.log,
    // print, root logs, `[ext]`) writes to stderr.
    host.set_json_out(opts.json);
    let codes = Arc::from(root.codes.clone());
    let root_start = std::time::Instant::now();
    // observation rides the return value (no post-return take protocol).
    let (outcome_res, root_exit_obs) = run_root(&mut host, codes);
    let root_ms = root_start.elapsed().as_millis();
    // FnTrace-fs: build the sourcemap + code_id two-tier index once only when the root fails,
    // reused by the root-failure report, related failed-receipt call chains, and the buffered `[testrt] reverted:` hint;
    // passing roots pay zero extra cost.
    let (fn_names, failed_reverted_notes) = if outcome_res.is_err() {
        let reverted_notes = host.drain_reverted_note_records();
        let mut obs_refs: Vec<&crate::vm::diag::ExitObservation> = Vec::new();
        if let Some(obs) = &root_exit_obs {
            obs_refs.push(obs);
        }
        for note in &reverted_notes {
            if let Some(obs) = &note.obs {
                obs_refs.push(obs);
            }
        }
        for rec in &host.receipt_history {
            if let Some(obs) = &rec.obs {
                obs_refs.push(obs);
            }
        }
        let index = if obs_refs.is_empty() {
            FnNameIndex::default()
        } else {
            build_fn_name_index(
                sec,
                &root.file,
                &host.runtime_sources,
                &obs_refs,
                &|addr| {
                    crate::vm::ContractAddress::from_addr(*addr, policy)
                        .ok()
                        .and_then(|c| host.chain.contract_sto(&c).ok().flatten())
                },
                policy,
            )
        };
        (index, reverted_notes)
    } else {
        host.drain_reverted_note_records();
        (FnNameIndex::default(), Vec::new())
    };
    // the root's buffered `[testrt] reverted:` notes flush
    // to stderr only when the root failed; a green run's negative
    // tests keep their receipt noise silent. `--verbose` prints live.
    if !opts.verbose && outcome_res.is_err() {
        for note in &failed_reverted_notes {
            eprintln!(
                "{}",
                render_reverted_note(note, &sec.render_names, &fn_names)
            );
        }
    }
    let mut entries = host.segments;
    // Settings-only test: one entry recording the settings (the old
    // settings-only-test law).
    if entries.is_empty() {
        if host.pending_settings.is_empty() && host.pending_advance_changes.is_empty() {
            // A root that produced no segments and no settings ran
            // only orchestration logic — still one ok entry, the
            // old empty-test shape.
        }
        let mut entry = LockEntry::new(host.test_id.clone());
        for line in &host.pending_settings {
            entry.push(line.clone());
        }
        // advance-only roots fold their advance changes
        // into the settings-only entry too — the same absorption the
        // first segment gets in `push_segment` (a root whose only
        // statement is `test.advance(..)` used to lose the advance
        // reward/author changes and its entry showed nothing).
        let render_names = &sec.render_names;
        for change in std::mem::take(&mut host.pending_advance_changes) {
            record_change_merged(&change, &mut entry, render_names);
        }
        entries.push(entry);
    }
    // #N law (§3.4.7 / old runner: ≥2 segments → #N, else plain id):
    // re-key after the run knows its segment count.
    if entries.len() >= 2 {
        for (idx, entry) in entries.iter_mut().enumerate() {
            entry.id = format!("{}#{}", entry.id, idx + 1);
        }
    }
    let outcome = match outcome_res {
        Ok(()) => {
            for entry in entries.iter_mut() {
                entry.result_ok();
            }
            TestOutcome {
                id: format!("{}::{}", sec.section, root.name),
                ok: true,
                failure: None,
                entries,
            }
        }
        Err(err) => {
            // Keep the original error in the record. The report adds the
            // exact assertion location and call paths from the observations.
            let raw = err.clone();
            let last_failed_receipt = host
                .receipt_history
                .iter()
                .rev()
                .find(|rec| rec.obs.is_some());
            let report = render_root_failure_report(
                &raw,
                &root.assertions,
                root_exit_obs.as_ref(),
                last_failed_receipt,
                &sec.render_names,
                &fn_names,
            );
            if let Some(entry) = entries.last_mut() {
                entry.result_err(&raw);
            }
            TestOutcome {
                id: format!("{}::{}", sec.section, root.name),
                ok: false,
                failure: Some(report),
                entries,
            }
        }
    };
    Ok((outcome, root_ms))
}

/// Run ONE prepared test file: prepare (phase 1), execute the selected
/// roots (phase 2), compare-or-bless the flavor-scoped lock (phase 3) and
/// assemble the [`FileReport`]. Never panics on a bad file — every failure
/// shape lands in `FileReport::error` or a root's `failure` text, and the
/// caller (`cmd_test`) renders the report and derives the exit code.
pub fn run_test_file(
    entry: &Path,
    opts: TestRtOptions,
    policy: &chain_policy::ChainPolicy,
) -> FileReport {
    // wall-clock timing — per root and whole file (the plain `finished
    // in` line, the JUnit suite time).
    let run_start = std::time::Instant::now();
    // The flavor-scoped lock path is known before any run work, so early
    // failures still report where the lock would live.
    // Flavor-scoped lock: `<file>.lock` (debug, default) or
    // `<file>.release.lock` (`fitshc test --release`).
    let lock_path = {
        let mut name = entry.file_name().unwrap_or_default().to_os_string();
        if opts.debug_mode {
            name.push(".lock");
        } else {
            name.push(".release.lock");
        }
        entry.with_file_name(name)
    };
    // a preparation failure is a file-level error in the
    // report (never a silent skip — the caller renders it and fails the run).
    let failed = |error: String| FileReport {
        file: entry.display().to_string(),
        roots: Vec::new(),
        passed: 0,
        failed: 0,
        lock_mismatches: Vec::new(),
        error: Some(error),
        lock_path: lock_path.clone(),
        lock_written: false,
        not_blessed: 0,
        elapsed_ms: run_start.elapsed().as_millis(),
        contract_addrs: Default::default(),
    };
    let run = match prepare_run(entry, &opts, policy) {
        Ok(r) => r,
        Err(e) => return failed(e),
    };
    let (all_outcomes, all_timings_ms) = match run_sections(&run, &opts, policy) {
        Ok(x) => x,
        Err(e) => return failed(e),
    };

    // the unmatched-binding sweep — every chain
    // binding name that matched no unit of this file (prepare or runtime)
    // warns once. Stderr only: the lock pins observable behavior, and a
    // zero-binding run prints nothing (zero drift for existing corpora).
    let chain_names: Vec<String> = run
        .prepared
        .sections
        .iter()
        .flat_map(|s| s.const_overrides.iter().map(|(n, _)| n.clone()))
        .collect();
    for name in testrt_front::binding_sweep_report(&chain_names) {
        eprintln!(
            "fitshc: warning: binding '{name}' matched no unit of this run (its value \
             compiled in nowhere) — check the spelling or remove it"
        );
    }
    // the run's burn records ride the lock header.
    let burn_lines: Vec<String> = testrt_front::burn_records_drain()
        .iter()
        .map(|r| r.lock_line())
        .collect();

    // Lock path was computed before the run so early failures could report it.
    let mut current = LockFile::new(LockHeader {
        params_hash: crate::params_digest(policy),
        height: run.prepared.state.height,
        kernels: run.prepared.kernel_ids.clone(),
        guard_level: opts.guard_level,
        burn: burn_lines,
    });
    for o in &all_outcomes {
        current.entries.extend(o.entries.iter().cloned());
    }
    current.sort();

    // counts travel in the report; the plain `id ... ok (Nms)` lines and
    // the `--- N passed...` summary render in `cmd_test` (once, one place).
    let mut pass = 0;
    let mut fail = 0;
    for o in &all_outcomes {
        if o.ok {
            pass += 1;
        } else {
            fail += 1;
        }
    }

    // T7 : a failed root never blesses. Its fresh
    // entries are withheld from the write; the old lock's entries for that
    // base survive (unless `--prune` drops them). `not_blessed` travels in
    // the report (the summary notes it; the exit code stays non-zero via the
    // root failures themselves).
    // BTP-"not blessed" only MEANS something on a bless — a plain or
    // `--locked` run writes no lock at all, so the count is 0 there (the
    // report used to leak `N not blessed` into every red `--locked` summary
    // and JSON document).
    let failed_bases: std::collections::BTreeSet<String> = all_outcomes
        .iter()
        .filter(|o| !o.ok)
        .map(|o| o.id.clone())
        .collect();
    let not_blessed = if opts.bless { failed_bases.len() } else { 0 };

    let (problems, lock_written) = match compare_or_bless_lock(
        &current,
        &lock_path,
        &opts,
        run.selected_bases.as_ref(),
        &failed_bases,
    ) {
        Ok(x) => x,
        Err(e) => return failed(e),
    };

    let mut contract_addrs = std::collections::BTreeMap::new();
    for sec in &run.prepared.sections {
        for (name, addr) in &sec.names.contracts {
            contract_addrs.insert(name.clone(), addr.to_readable());
        }
    }

    FileReport {
        file: run.file,
        roots: all_outcomes
            .into_iter()
            .enumerate()
            .map(|(idx, o)| RootReport {
                id: o.id,
                ok: o.ok,
                failure: o.failure,
                time_ms: all_timings_ms.get(idx).copied().unwrap_or(0),
            })
            .collect(),
        passed: pass,
        failed: fail,
        lock_mismatches: problems,
        error: None,
        lock_path,
        lock_written,
        not_blessed,
        elapsed_ms: run_start.elapsed().as_millis(),
        contract_addrs,
    }
}

pub(super) fn run_sandbox(host: &mut TestRtHost<'_>, codes: Arc<[u8]>) -> sys::Ret<Value> {
    let sandbox = host.chain.chain.sandbox();
    let (result, obs) =
        sandbox.run_root(codes, host.lib_table.clone(), host.guards.gas_budget, host);
    host.root_exit = obs;
    result
}

/// run the orchestration root and return the exit observation with the
/// result (no "read exactly once after return" protocol).
pub(super) fn run_root(
    host: &mut TestRtHost<'_>,
    codes: Arc<[u8]>,
) -> (Result<(), String>, Option<crate::vm::diag::ExitObservation>) {
    // Block-end forced modifier clear : the host is per-test so the
    // drop covers it; the explicit clear keeps the intent visible.
    let res = run_sandbox(host, codes);
    host.clear_modifiers();
    let mapped = res.map(|_| ()).map_err(|e| {
        // The VM entry wraps ItrErr as `Code(N): message`; the runner-facing
        // text keeps the bare receipt form (`require failed: ..`) — the same
        // carrier strip the SimExec adapter applies.
        crate::simexec::normalize_error_text(&e.to_string())
    });
    let obs = if mapped.is_err() {
        host.take_root_exit_obs()
    } else {
        None
    };
    (mapped, obs)
}
