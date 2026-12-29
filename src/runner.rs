//! Receipts, state changes, and reporting shared by local tests and calls.
//! Loading a prebuilt contract consumes a deploy nonce without submitting
//! a transaction or running its constructor.

use std::collections::BTreeMap;

use crate::vm::Value;
use field::{Address, Amount, Hash};

use crate::lockfile::LockEntry;
use crate::txbuild::Names;

/// One log record from a transaction: emitter contract + values.
#[derive(Debug, Clone)]
pub struct LogRecord {
    pub emitter: Address,
    pub parts: Vec<String>,
}

/// One state change from a transaction's write set.
#[derive(Debug, Clone)]
pub enum ChangeRecord {
    Hac {
        who: Address,
        from: Amount,
        to: Amount,
    },
    Sat {
        who: Address,
        from: u64,
        to: u64,
    },
    Hacd {
        who: Address,
        from: Vec<String>,
        to: Vec<String>,
    },
    Asset {
        who: Address,
        serial: u64,
        from: Amount,
        to: Amount,
    },
    Storage {
        contract: Address,
        key: Vec<u8>,
        from: Vec<u8>,
        to: Vec<u8>,
    },
    Edition {
        contract: Address,
        from: u64,
        to: u64,
    },
}

/// Receipt of one executed transaction.
#[derive(Debug, Clone)]
pub struct Receipt {
    pub tx_id: Hash,
    pub ok: bool,
    /// Full error text (revert message or pre-check failure), `None` on ok.
    pub error: Option<String>,
    /// True when the failure came from execution (a revert), not a
    /// pre-check (bad signature, insufficient fee/gas...).
    pub reverted: bool,
    pub gas_compute: u64,
    pub gas_resource: u64,
    pub gas_storage: u64,
    /// Historical simulator buckets in compute, resource, storage order.
    /// Kept separate from the six fields exposed to test programs.
    pub successful_call_gas: [u64; 3],
    pub logs: Vec<LogRecord>,
    pub changes: Vec<ChangeRecord>,
    /// Structured error facts for tools. No field depends on the display message.
    pub failure: Option<devchain::sim::simchain::SimFailure>,
    pub exit_obs: Option<crate::vm::diag::ExitObservation>,
}

/// The execution backend the prelude builder and the new test backend
/// drive. Implemented by the SimChain adapter (`simexec::SimExec`) —
/// everything here is what the caller needs from it.
pub trait ExecChain {
    /// Current block height.
    fn height(&self) -> u64;
    /// allocate the next transaction timestamp from the chain counter.
    fn alloc_timestamp(&mut self) -> u64;
    /// Execute one signed transaction in a fresh block (height +1 per tx);
    /// on failure the block's writes are discarded and the receipt carries
    /// the error text.
    fn execute_tx(&mut self, tx: crate::txbuild::StdTransaction) -> Receipt;
    /// Push N empty blocks; `by` is the coinbase receiver (None = the
    /// state.json author). Returns the new height plus the block writes
    /// (coinbase rewards) as lock-file changes.
    fn advance(
        &mut self,
        by: Option<Address>,
        blocks: u64,
    ) -> Result<(u64, Vec<ChangeRecord>), String>;
    /// Direct ledger/KV writes (environment settings; no gas, no receipt).
    fn set_hac(&mut self, who: &Address, amount: &Amount) -> Result<(), String>;
    fn set_sat(&mut self, who: &Address, satoshi: u64) -> Result<(), String>;
    fn set_asset(&mut self, who: &Address, serial: u64, amount: &Amount) -> Result<(), String>;
    fn set_diamonds(&mut self, who: &Address, names: &[String]) -> Result<(), String>;
    /// Write one contract KV entry with credit filled (the prelude
    /// `storage` statement carries raw bytes — the same shapes the chain's
    /// own key law derives).
    fn set_storage(&mut self, contract: &Address, key: &[u8], value: &[u8]) -> Result<(), String>;
    /// Load a `.code` file's bytes as a live contract at `addr` (no
    /// transaction, no Construct; edition via `calc_edition`).
    fn load_code(&mut self, addr: &Address, bytes: &[u8]) -> Result<(), String>;
    /// Deep-copy the whole simulation state (per-run fork).
    fn fork(&self) -> Self
    where
        Self: Sized;
}

/// A single run's outcome (one report/lock batch worth).  BUILD-TEST-PLAN
/// `skipped_debug_only` is gone — it was permanently `false` (every
/// debug-only root runs; nothing ever skipped), so the field carried no
/// information and only polluted the report shape.
pub struct TestOutcome {
    pub id: String,
    pub ok: bool,
    pub failure: Option<String>,
    pub entries: Vec<LockEntry>,
}

///reverse name lookup shared with the new test backend.
pub fn name_or_addr(addr: &Address, names: &Names) -> String {
    // Reverse-lookup through the shared table: accounts and contracts.
    for (name, candidate) in names.contracts.iter() {
        if candidate == addr {
            return name.clone();
        }
    }
    for (name, acc) in names.accounts.iter() {
        if names.policy.account_address(*acc.address()) == *addr {
            return name.clone();
        }
    }
    addr.to_readable()
}

// ---------------------------------------------------------------------------
// Lock-entry rendering helpers (shared formatting pins)
/// Join log value texts with single spaces (lock-line form without the
/// emitter prefix).
pub fn log_record_parts(parts: &[String]) -> String {
    parts.join(" ")
}

/// A source location resolved by the section loader, including fragments.
#[derive(Debug, Clone)]
pub struct AssertSite {
    pub text: String,
    pub file: String,
    pub line: u32,
}

impl AssertSite {
    fn render(&self) -> String {
        format!("{}:{}: assert failed: {}", self.file, self.line, self.text)
    }
}

/// Instruction offsets only identify assertions within one compiled root.
/// A hand-written require may carry exactly the same value as an assertion.
#[derive(Debug, Clone)]
pub struct AssertMap {
    code_id: [u8; 32],
    sites: BTreeMap<u32, AssertSite>,
}

impl AssertMap {
    pub(crate) fn new(codes: &[u8], sites: BTreeMap<u32, AssertSite>) -> Self {
        Self {
            code_id: sys::calculate_hash(codes),
            sites,
        }
    }

    pub fn lookup(&self, obs: &crate::vm::diag::ExitObservation) -> Option<&AssertSite> {
        let trap = obs.trap.as_ref()?;
        if trap.kind != crate::vm::diag::TrapKind::Require
            || trap.depth != 0
            || trap.code_id != self.code_id
        {
            return None;
        }
        let site = self.sites.get(&trap.pc)?;
        let line = match trap.value.as_ref()? {
            Value::U8(n) => u32::from(*n),
            Value::U16(n) => u32::from(*n),
            Value::U32(n) => *n,
            Value::U64(n) => u32::try_from(*n).ok()?,
            Value::U128(n) => u32::try_from(*n).ok()?,
            _ => return None,
        };
        (line == site.line).then_some(site)
    }

    /// Keep the original error unless the VM identifies a known assertion.
    pub fn render(&self, error: &str, obs: Option<&crate::vm::diag::ExitObservation>) -> String {
        obs.and_then(|obs| self.lookup(obs))
            .map(AssertSite::render)
            .unwrap_or_else(|| error.to_owned())
    }
}

/// Amount text for lock lines: the fin form `1024:248` (what Amount::from
/// accepts back). Zero renders as `0:0`.
pub fn render_amount(a: &Amount) -> String {
    a.to_fin_string()
}

/// Storage key: ≤11 bytes → `0x` hex plaintext; longer → sha256 digest
/// preview (first 16 hex chars) so lines stay stable and short.
pub fn render_key(key: &[u8]) -> String {
    if key.len() <= 11 {
        format!("0x{}", hex::encode(key))
    } else {
        let d = sys::calculate_hash(key);
        format!("0x{}..", &hex::encode(d)[..16])
    }
}

/// Storage value: always full `0x` hex (values are user data, not keys).
pub fn render_value(v: &[u8]) -> String {
    format!("0x{}", hex::encode(v))
}

/// Print one receipt's logs (`<emitter>: <parts...>`). This is the live
/// log surface the test backend drives under `--verbose` (D3: the
/// wording used to name a retired `--debug` print mode; retired the
/// `print` shorthand, so the emitter/log form is the only rendering).
pub fn print_receipt_logs(receipt: &Receipt, names: &Names) {
    for log in &receipt.logs {
        let mut parts = log.parts.iter();
        let tag = parts.next().cloned().unwrap_or_default();
        let rest: Vec<&str> = parts.map(|s| s.as_str()).collect();
        let emitter = name_or_addr(&log.emitter, names);
        println!("  [{emitter}] log {}: {}", tag, rest.join(" "));
    }
}
