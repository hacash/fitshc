//! the SimChain adapter — implements the runner's [`ExecChain`] on top
//! of `devchain::sim::simchain::SimChain`.
//!
//! Write-set decoding: each receipt carries the
//! settled write set WITH the replaced (`before`) values, and the adapter
//! turns that write set directly into the five lock-file change classes
//! (HAC / SAT / HACD / asset balances, contract storage, contract edition)
//! through [`classify_change`] — no full-disk snapshot diff. Multi-block
//! advances net-merge their per-block write sets (first `before` / last
//! `after` per key, sorted) so the records stay identical to the retired
//! whole-window diff. The state-key namespaces: `0x0b` balance, `0xca`
//! contract edition, `0xcd` contract KV. `0x0a` (tx-exist) and bookkeeping
//! keys are ignored. `disk_entries()` survives only for the failure dump.

/// Accumulated write set per key: (first value, latest value).
type NetMap = BTreeMap<Vec<u8>, (Option<Vec<u8>>, Option<Vec<u8>>)>;

use std::collections::BTreeMap;

use crate::vm::ContractAddress;
use crate::vm::Value;
use devchain::sim::simchain::{SimChain, SimReceipt, SimWrite};
use field::{Address, Amount, Decode};
use vmwire::receipt::{LOG_TOPIC, VmLog};

use crate::runner::{ChangeRecord, ExecChain, LogRecord, Receipt};

fn profile(policy: &chain_policy::ChainPolicy) -> devchain::sim::simchain::SimProfile {
    let chain = mainnet_exec_params::execution_profile();
    devchain::sim::simchain::SimProfile::for_chain(
        chain.chain_id,
        chain.mint,
        chain.params,
        chain.limits,
        policy.clone(),
    )
    .with_rules(chain.flags_at, chain.protocol_rules_at)
}

pub struct SimExec {
    pub chain: SimChain,
    /// --debug mode — the chain relaxes the contract-log scalar check and
    /// receipt log parts render printable bytes as text (so a `log('t', ..)`
    /// part shows `t [2, 4]` instead of 0x hex).
    debug_logs: bool,
}

impl SimExec {
    pub fn new(chain: SimChain) -> Self {
        SimExec {
            chain,
            debug_logs: false,
        }
    }

    /// turn the debug-log relaxation on (see [`SimChain::set_debug_logs`]).
    pub fn set_debug_logs(&mut self, on: bool) {
        self.debug_logs = on;
        self.chain.set_debug_logs(on);
    }

    /// Build the chain from a state.json prelude (height/author/balances/
    /// storage) with the run's name table. `None` = the empty default
    /// (height 0, zero author).
    pub fn from_state_json(
        json: Option<&str>,
        names: &std::collections::HashMap<String, Address>,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Self, String> {
        let chain = match json {
            Some(text) if !text.trim().is_empty() => {
                SimChain::with_state_json(text, names, profile(policy))
                    .map_err(|e| format!("state.json: {e}"))?
            }
            _ => SimChain::new(profile(policy)).map_err(|e| format!("sim chain: {e}"))?,
        };
        let mut exec = SimExec {
            chain,
            debug_logs: false,
        };
        exec.chain
            .set_next_timestamp(crate::plan::DEFAULT_BASE_TIMESTAMP);
        Ok(exec)
    }

    /// like [`Self::from_state_json`], but
    /// the state.json world (storage credits / KV height stamps) is written
    /// at `base_height` while the state.json's own height stays the semantic
    /// anchor.  `fitshc test` passes `H.saturating_sub(k + 1)` (H = state.json
    /// height, k = the blocks the section's prelude consumes: deploy
    /// transactions plus advance blocks — T6) so the prelude blocks land
    /// at H−k ..= H−1 and the first test block executes AT H — the height
    /// history stays monotonic (the fork rewind is gone).
    pub fn from_state_json_at(
        json: Option<&str>,
        names: &std::collections::HashMap<String, Address>,
        base_height: u64,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<Self, String> {
        let chain = match json {
            Some(text) if !text.trim().is_empty() => {
                SimChain::with_state_json_at(text, names, base_height, profile(policy))
                    .map_err(|e| format!("state.json: {e}"))?
            }
            _ => SimChain::new(profile(policy)).map_err(|e| format!("sim chain: {e}"))?,
        };
        let mut exec = SimExec {
            chain,
            debug_logs: false,
        };
        // fitshc test/call stamp from DEFAULT_BASE_TIMESTAMP, not the
        // simcore origin — one counter for prelude + root after seeding.
        exec.chain
            .set_next_timestamp(crate::plan::DEFAULT_BASE_TIMESTAMP);
        Ok(exec)
    }
}

impl SimExec {
    /// contract storage object lookup.
    pub fn contract_sto(
        &self,
        address: &crate::vm::ContractAddress,
    ) -> sys::Ret<Option<crate::vm::contract::ContractSto>> {
        self.chain.contract_sto(address)
    }

    /// Allocate the next transaction timestamp.
    pub fn alloc_timestamp(&mut self) -> u64 {
        self.chain.alloc_timestamp()
    }

    /// seed the shared timestamp counter.
    pub fn set_next_timestamp(&mut self, ts: u64) {
        self.chain.set_next_timestamp(ts);
    }

    /// current height (also on [`crate::runner::ExecChain`]).
    pub fn height(&self) -> u64 {
        self.chain.height()
    }

    /// account balance read.
    pub fn balance(&self, addr: &Address) -> sys::Ret<Option<field::Balance>> {
        self.chain.balance(addr)
    }

    /// contract KV read (active / absent / recoverable).
    pub fn get_contract_kv(
        &self,
        contract: &Address,
        key: &Value,
    ) -> sys::Ret<devchain::sim::simchain::ContractKvRead> {
        self.chain.get_contract_kv(contract, key)
    }

    /// raw settled-disk get.
    pub fn state_get(&self, key: &[u8]) -> sys::Ret<Option<Vec<u8>>> {
        self.chain.state_get(key)
    }
}

/// The old receipt marks an outermost rejection as a revert. A failing
/// nested entry inside a fault carrier retains the outer fault classification.
fn is_exec_revert(obs: &hvm::diag::ExitObservation) -> bool {
    use hvm::diag::ExitKind;
    match obs.kind {
        ExitKind::Revert => true,
        ExitKind::Abort => false,
        ExitKind::Fault => {
            // Preserve the legacy top-level trap flag. A returned value is
            // diagnostic data, not evidence that the entry was recoverable.
            obs.trap.as_ref().is_some_and(|t| t.depth == 0)
        }
    }
}

fn clamp_u64(v: i64) -> u64 {
    v.max(0) as u64
}

/// Format the human-readable receipt by stripping the outer revert or
/// abort label. This only affects the text exposed through `r["error"]`.
/// Failure classification, lock comparison and assertion lookup all use
/// the structured observations carried alongside this text.
pub fn normalize_error_text(text: &str) -> String {
    let mut t = text.trim();
    if let Some(rest) = t.strip_prefix("[revert] ") {
        t = rest.trim();
    }
    // UserAbort(651): require failed: 401u16  →  require failed: 401u16
    // ThrowAbort(652): VM return failed: 42u64  →  VM return failed: 42u64
    //
    // Retain the action carrier in the human-readable receipt.
    for carrier in ["UserAbort(", "ThrowAbort("] {
        if let Some(rest) = t.strip_prefix(carrier)
            && let Some(idx) = rest.find("): ")
        {
            t = &rest[idx + 3..];
        }
    }
    t.to_string()
}

fn convert_receipt(
    r: &SimReceipt,
    changes: Vec<ChangeRecord>,
    debug_logs: bool,
    policy: &chain_policy::ChainPolicy,
) -> Receipt {
    let error = r.error.as_deref().map(normalize_error_text);
    let reverted = !r.success && r.exit_obs.as_ref().is_some_and(is_exec_revert);
    Receipt {
        tx_id: r.tx_id,
        failure: if r.success { None } else { r.failure.clone() },
        ok: r.success,
        error,
        reverted,
        gas_compute: clamp_u64(r.gas_buckets.compute),
        gas_resource: clamp_u64(r.gas_buckets.resource),
        gas_storage: clamp_u64(r.gas_buckets.storage),
        successful_call_gas: [
            clamp_u64(r.successful_call_gas.compute),
            clamp_u64(r.successful_call_gas.resource),
            clamp_u64(r.successful_call_gas.storage),
        ],
        logs: decode_logs(&r.logs, debug_logs, policy),
        changes,
        // O3 (spec B4, ): carry the structured observation through —
        // failed transactions only (double guard: `SimReceipt` already drops
        // it on success; a success here drops it again).
        exit_obs: if r.success { None } else { r.exit_obs.clone() },
    }
}

fn decode_logs(
    logs: &[base::tx_view::LogEntry],
    debug_logs: bool,
    policy: &chain_policy::ChainPolicy,
) -> Vec<LogRecord> {
    let mut out = Vec::new();
    for entry in logs {
        // T7 --debug: complex log values ride the `vm-debug` text carrier
        // (`<addr.readable>\u{1f}<part>\u{1f}..`, see hvm::tools::debug_text_entry).
        if entry.topic == "vm-debug" {
            let text = String::from_utf8_lossy(&entry.data);
            let mut chunks = text.split('\u{1f}');
            let Some(emitter_text) = chunks.next() else {
                continue;
            };
            let Ok(emitter) = Address::from_readable(emitter_text, policy.context()) else {
                continue;
            };
            out.push(LogRecord {
                emitter,
                parts: chunks.map(|c| c.to_string()).collect(),
            });
            continue;
        }
        if entry.topic != LOG_TOPIC {
            continue;
        }
        match VmLog::from_bytes(&entry.data, policy.context()) {
            Ok(log) => {
                let mut parts = vec![log_value_text(&log.topic0, debug_logs)];
                for t in [&log.topic1, &log.topic2, &log.topic3] {
                    if !matches!(t, Value::Nil) {
                        parts.push(log_value_text(t, debug_logs));
                    }
                }
                parts.push(log_value_text(&log.data, debug_logs));
                out.push(LogRecord {
                    emitter: log.addr,
                    parts,
                });
            }
            Err(e) => {
                // an undecodable HVM log entry must not vanish
                // silently — keep the raw bytes visible in the record and
                // warn on stderr so the loss is diagnosable.
                eprintln!(
                    "[simexec] undecodable vm log entry ({} bytes): {e}; raw 0x{}",
                    entry.data.len(),
                    hex::encode(&entry.data)
                );
                out.push(LogRecord {
                    emitter: policy.account_address([0; Address::SIZE]),
                    parts: vec![
                        "undecodable".to_string(),
                        format!("0x{}", hex::encode(&entry.data)),
                    ],
                });
            }
        }
    }
    out
}

/// Display form of a logged value. `debug_logs` (--debug) renders printable
/// ASCII bytes as text — log tags and readable outputs; lock-file rendering
/// keeps the pinned 0x-hex form via [`value_text`].
fn log_value_text(v: &Value, debug_logs: bool) -> String {
    if debug_logs
        && let Value::Bytes(b) = v
        && !b.is_empty()
        && b.iter().all(|c| (0x20..0x7f).contains(c))
    {
        return String::from_utf8_lossy(b).to_string();
    }
    value_text(v)
}

/// Display form of a logged value: integers decimal, bytes 0x-hex, the rest
/// through the JSON form.
pub fn value_text(v: &Value) -> String {
    match v {
        Value::U8(n) => n.to_string(),
        Value::U16(n) => n.to_string(),
        Value::U32(n) => n.to_string(),
        Value::U64(n) => n.to_string(),
        Value::U128(n) => n.to_string(),
        Value::Bytes(b) => format!("0x{}", hex::encode(b)),
        Value::Address(a) => a.to_readable(),
        Value::Nil => "nil".to_string(),
        other => hvm::tools::value_json(other),
    }
}

fn decode_balance(raw: Option<&[u8]>) -> Option<field::Balance> {
    let raw = raw?;
    let (b, _) = field::Balance::decode(raw, ()).ok()?;
    Some(b)
}

/// Diff two sorted disk snapshots into lock-file change records. Retired
/// from the execution path by T7  — kept as the
/// reference oracle the writes-path equivalence test compares against
/// (`writes_path_matches_disk_diff`) and for the helper-level unit tests.
pub fn diff_changes(
    before: &[(Vec<u8>, Vec<u8>)],
    after: &[(Vec<u8>, Vec<u8>)],
) -> Vec<ChangeRecord> {
    let bmap: BTreeMap<Vec<u8>, Vec<u8>> = before.iter().cloned().collect();
    let amap: BTreeMap<Vec<u8>, Vec<u8>> = after.iter().cloned().collect();
    let mut out = Vec::new();
    for (key, aval) in &amap {
        let bval = bmap.get(key);
        if bval.map(|b| b == aval).unwrap_or(false) {
            continue;
        }
        classify_change(
            key,
            bval.map(|b| b.as_slice()),
            Some(aval.as_slice()),
            &mut out,
        );
    }
    for (key, bval) in &bmap {
        if !amap.contains_key(key) {
            classify_change(key, Some(bval.as_slice()), None, &mut out);
        }
    }
    out
}

/// T7 : one settled write set (each [`SimWrite`]
/// carrying its replaced `before` value) → ChangeRecords, straight from the
/// receipt — no disk snapshot pair. The records come out in [`diff_changes`]'
/// canonical order, NOT in write order (BTP-the write set's arrival
/// order is an implementation detail — the same batch must always render the
/// same lock lines): net-merge per key (first `before` / last `after`), then
/// present keys key-sorted, deletions key-sorted. A write that lands the
/// value it replaced produces no line (the disk diff never saw it either).
pub fn changes_from_writes(writes: &[SimWrite]) -> Vec<ChangeRecord> {
    let mut net: NetMap = BTreeMap::new();
    for w in writes {
        net.entry(w.key.clone())
            .and_modify(|e| e.1 = w.value.clone())
            .or_insert((w.before.clone(), w.value.clone()));
    }
    emit_net_changes(net)
}

/// Render a net `key → (before, after)` map in [`diff_changes`]' order:
/// entries that exist after the batch (changed or added) in key order, then
/// the keys the batch deleted, also in key order. An unchanged key (equal
/// before/after, including "absent on both sides") produces no line.
fn emit_net_changes(net: NetMap) -> Vec<ChangeRecord> {
    let mut out = Vec::new();
    for present in [true, false] {
        for (key, (before, after)) in &net {
            if after.is_some() != present || before == after {
                continue;
            }
            classify_change(key, before.as_deref(), after.as_deref(), &mut out);
        }
    }
    out
}

fn classify_change(
    key: &[u8],
    before: Option<&[u8]>,
    after: Option<&[u8]>,
    out: &mut Vec<ChangeRecord>,
) {
    let prefix = key.first().copied().unwrap_or(0);
    match prefix {
        base::corestate::KEY_BALANCE if key.len() == 1 + Address::SIZE => {
            let addr = Address::from(
                key[1..1 + Address::SIZE]
                    .try_into()
                    .unwrap_or([0u8; Address::SIZE]),
            );
            let b = decode_balance(before);
            let a = decode_balance(after);
            let get_hac = |b: &Option<field::Balance>| {
                b.as_ref()
                    .map(|x| x.hacash.clone())
                    .unwrap_or_else(Amount::zero)
            };
            let get_sat = |b: &Option<field::Balance>| {
                b.as_ref()
                    .map(|x| x.satoshi.to_satoshi().uint())
                    .unwrap_or(0)
            };
            let hac_b = get_hac(&b);
            let hac_a = get_hac(&a);
            if hac_b != hac_a {
                out.push(ChangeRecord::Hac {
                    who: addr,
                    from: hac_b,
                    to: hac_a,
                });
            }
            let (sat_b, sat_a) = (get_sat(&b), get_sat(&a));
            if sat_b != sat_a {
                out.push(ChangeRecord::Sat {
                    who: addr,
                    from: sat_b,
                    to: sat_a,
                });
            }
            // Diamond ownership renders through the 0x10 owned-list record
            // (real names) — the balance's diamond count here no longer
            // produces placeholder lines.
            let assets = |b: &Option<field::Balance>| -> Vec<(u64, Amount)> {
                b.as_ref()
                    .map(|x| {
                        x.assets
                            .as_list()
                            .iter()
                            .map(|a| (a.serial.uint(), Amount::zhu(a.amount.uint())))
                            .collect()
                    })
                    .unwrap_or_default()
            };
            let (as_b, as_a) = (assets(&b), assets(&a));
            if as_b != as_a {
                for (serial, from, to) in merge_assets(&as_b, &as_a) {
                    out.push(ChangeRecord::Asset {
                        who: addr,
                        serial,
                        from,
                        to,
                    });
                }
            }
        }
        base::corestate::KEY_DIAMOND_OWNED if key.len() == 1 + Address::SIZE => {
            // Diamond owned-list record: key = 0x10 || address, value =
            // DiamondOwnedForm { names: BytesW4 } — 6-byte names back to
            // back (the lock line carries the real names).
            let addr = Address::from(
                key[1..1 + Address::SIZE]
                    .try_into()
                    .unwrap_or([0u8; Address::SIZE]),
            );
            let names = |raw: Option<&[u8]>| -> Vec<String> {
                raw.and_then(|r| field::DiamondOwnedForm::decode(r, ()).ok())
                    .map(|(f, _)| {
                        f.names
                            .as_ref()
                            .chunks_exact(field::DiamondName::SIZE)
                            .map(|c| String::from_utf8_lossy(c).to_string())
                            .collect()
                    })
                    .unwrap_or_default()
            };
            let from = names(before);
            let to = names(after);
            if from != to {
                out.push(ChangeRecord::Hacd {
                    who: addr,
                    from,
                    to,
                });
            }
        }
        hvm::state::KEY_CONTRACT_EDITION if key.len() == 1 + Address::SIZE => {
            // Contract edition record: key = 0xca || address (21 raw bytes);
            // value = ContractEdition { revision u16, raw_size u32, hash 32B }.
            // The lock line renders the revision (the contract version
            // number, PLAN pinned semantics 10).
            let addr = Address::from(
                key[1..1 + Address::SIZE]
                    .try_into()
                    .unwrap_or([0u8; Address::SIZE]),
            );
            let rev = |raw: Option<&[u8]>| -> u64 {
                raw.and_then(|r| crate::vm::contract::ContractEdition::decode(r, ()).ok())
                    .map(|(e, _)| e.revision.uint() as u64)
                    .unwrap_or(0)
            };
            let from = rev(before);
            let to = rev(after);
            if from != to {
                out.push(ChangeRecord::Edition {
                    contract: addr,
                    from,
                    to,
                });
            }
        }
        hvm::state::KEY_CONTRACT_KV if key.len() > 1 => {
            let (contract, key_text) = hvm::state::split_ctrt_kv_slot(&key[1..])
                .unwrap_or((Address::default(), &key[1..]));
            let val = |raw: Option<&[u8]>| {
                let record = raw.unwrap_or_default();
                hvm::state::ValueSto::encoded_payload(record)
                    .unwrap_or(record)
                    .to_vec()
            };
            out.push(ChangeRecord::Storage {
                contract,
                key: key_text.to_vec(),
                from: val(before),
                to: val(after),
            });
        }
        _ => {}
    }
}

fn merge_assets(before: &[(u64, Amount)], after: &[(u64, Amount)]) -> Vec<(u64, Amount, Amount)> {
    let mut out = Vec::new();
    for (serial, amt) in after {
        let old = before
            .iter()
            .find(|(s, _)| s == serial)
            .map(|(_, a)| a.clone())
            .unwrap_or_else(Amount::zero);
        if &old != amt {
            out.push((*serial, old, amt.clone()));
        }
    }
    for (serial, amt) in before {
        if !after.iter().any(|(s, _)| s == serial) {
            out.push((*serial, amt.clone(), Amount::zero()));
        }
    }
    out
}

impl ExecChain for SimExec {
    fn height(&self) -> u64 {
        self.chain.height()
    }

    fn alloc_timestamp(&mut self) -> u64 {
        self.chain.alloc_timestamp()
    }

    fn execute_tx(&mut self, tx: crate::txbuild::StdTransaction) -> Receipt {
        // T7 : the ChangeRecords come from the
        // receipt's write set (each write carrying its `before` value) —
        // no full-disk snapshot pair, no `disk_entries()` diff.
        let r = self.chain.execute_standard(tx);
        convert_receipt(
            &r,
            changes_from_writes(&r.writes),
            self.debug_logs,
            &self.chain.address_policy(),
        )
    }

    fn advance(
        &mut self,
        by: Option<Address>,
        blocks: u64,
    ) -> Result<(u64, Vec<ChangeRecord>), String> {
        let writes = self
            .chain
            .advance_net(blocks, by)
            .map_err(|e| e.to_string())?;
        Ok((self.chain.height(), changes_from_writes(&writes)))
    }

    fn set_hac(&mut self, who: &Address, amount: &Amount) -> Result<(), String> {
        self.chain
            .set_balance_hac(who, amount.clone())
            .map_err(|e| e.to_string())
    }

    fn set_sat(&mut self, who: &Address, satoshi: u64) -> Result<(), String> {
        self.chain
            .set_balance_sat(who, satoshi)
            .map_err(|e| e.to_string())
    }

    fn set_asset(&mut self, who: &Address, serial: u64, amount: &Amount) -> Result<(), String> {
        // an unusable amount must fail the setting, not silently
        // write zero atoms — sub-zhu precision refuses via the exact
        // conversion, a value beyond the u64 atom width refuses via try_from.
        let atoms = amount
            .to_zhu_u128_exact()
            .and_then(|zhu| {
                u64::try_from(zhu)
                    .map_err(|_| sys::Error::fault(format!("amount {amount} overflow zhu u64")))
            })
            .map_err(|e| format!("test.set_asset: {e}"))?;
        self.chain
            .set_balance_assets(who, &[(serial, atoms)])
            .map_err(|e| e.to_string())
    }

    fn set_diamonds(&mut self, who: &Address, names: &[String]) -> Result<(), String> {
        let refs: Vec<&str> = names.iter().map(|s| s.as_str()).collect();
        self.chain
            .set_balance_diamonds(who, &refs)
            .map_err(|e| e.to_string())
    }

    fn set_storage(&mut self, contract: &Address, key: &[u8], value: &[u8]) -> Result<(), String> {
        let cadr = ContractAddress::from_addr(*contract, &self.chain.address_policy())
            .map_err(|e| e.to_string())?;
        self.chain
            .set_contract_kv(
                &cadr,
                Value::Bytes(key.to_vec()),
                Value::Bytes(value.to_vec()),
            )
            .map_err(|e| e.to_string())
    }

    fn load_code(&mut self, addr: &Address, bytes: &[u8]) -> Result<(), String> {
        let cadr = ContractAddress::from_addr(*addr, &self.chain.address_policy())
            .map_err(|e| e.to_string())?;
        self.chain
            .load_contract_code(&cadr, bytes)
            .map_err(|e| e.to_string())
    }

    fn fork(&self) -> Self {
        SimExec {
            chain: self.chain.fork(),
            debug_logs: self.debug_logs,
        }
    }
}
