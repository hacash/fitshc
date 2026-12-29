//! The frontend resolves and compiles a test file. The backend applies its
//! ordered prelude, then forks the settled development chain for each root.
//! The first test block runs at the height in state.json. The orchestration
//! VM routes library slots 254 and 255 to test hooks and main submissions.
//!
//! Each submission uses the current envelope until test.new_tx resets it.
//! Failed transactions discard state and retain diagnostics. Receipt maps
//! expose status, display text, the require value and the three gas buckets.
//! The fail_* hooks read observations collected by the executing VM.
//!
//! Lock segments are sorted by root and step. Failed submissions record
//! their stage, numeric codes, and typed values independently of wording.

pub(crate) mod argv_abi;
mod backend;

mod diagnostic;
mod dispatch;

mod guards;
mod hooks;
mod locks;

mod trace;

use crate::vm::Value;
use crate::vm::action::P2SHScriptProve;
use field::{Address, Amount};
use std::collections::BTreeMap;
use std::path::PathBuf;

use crate::lockfile::LockEntry;
use crate::runner::{ChangeRecord, LogRecord};
use crate::simexec::SimExec;
use crate::testrt_front::{DeployCounters, PreparedSection};
use crate::txbuild::{self, Names};

// Public surface — the paths the pre-split file exposed stay identical
// (`bin/fitshc.rs`, `testrt_front.rs` and the docs link through here).
pub use argv_abi::unpack_argv;
pub(crate) use backend::compile_fitsh_tests_cached;
pub use backend::{FileReport, RootReport, TestRtOptions, name_or_addr_merged, run_test_file};

pub use diagnostic::failure_key;
pub use dispatch::receipt_value;
pub use guards::GuardConfig;
pub(crate) use hooks::HOOK_NAMES;
pub use trace::render_receipt_call_path;

// Module glue: the struct's field types from the submodules (the `tests`
// module imports its names explicitly from the same places).
use hooks::HookSigns;

/// The envelope DRAFT state (as revised by REFACTOR §1.B): the five
/// fields by / gas / fee / signers / message / blob form ONE persistent draft
/// per test root. Submits (main / test.deploy) and `advance` PURELY READ it —
/// nothing is consumed anymore; `test.new_tx()` is the only reset (every
/// field back to system defaults). Unset fields resolve at the consumption
/// point: `by` → the default-by table (first declared account, fallback
/// caller), `gas` → 17, `fee` → the file default (`1:240`),
/// signers/message/blob → empty. message/blob keep append semantics (one tx
/// may carry several entries). The `fee` field is FIX- (N4).
///
/// `transfers_before` / `transfers_after` join the same draft
/// with the same law — `test.attach_transfer*(..)` accumulates in declaration
/// order, every main submit packs them on the declared side of the main call,
/// and `test.new_tx()` clears them (no implicit consumption).
#[derive(Default, Clone)]
struct Modifiers {
    by: Option<String>,
    gas: Option<u8>,
    fee: Option<Amount>,
    signers: Vec<String>,
    messages: Vec<Vec<u8>>,
    blobs: Vec<Vec<u8>>,
    transfers_before: Vec<txbuild::TransferSpec>,
    transfers_after: Vec<txbuild::TransferSpec>,
    /// P2SH unlock proofs prepended on the next submit (kind 46, TOP).
    p2sh_proves: Vec<(Address, P2SHScriptProve)>,
}

/// the payload source of a `test.update` submission.
/// (GP-T456 the raw `update_payload` form is retired — the source-stem
/// form covers every real scenario.)
enum UpdatePayload {
    /// `test.update(contract, "stem")` — a deploy-source stem resolved like
    /// `test.deploy` (sibling `<stem>.fitsh`, else `<stem>.code`).
    Source(String),
}

// ---------------------------------------------------------------------------
// The orchestration host: external container + run submitter
// ---------------------------------------------------------------------------

/// A submitted receipt, its logs and any observed VM failure. Log matching
/// uses the six visible fields. Diagnostic hooks prefer the submitted map.
pub(super) struct ReceiptRecord {
    /// Shared identity of the returned map. Diagnostic lookups can distinguish
    /// two submissions even when their six public status fields coincide.
    pub identity: Option<Value>,
    pub stage: Option<&'static str>,
    pub items: Vec<Value>,
    pub logs: Vec<LogRecord>,
    /// Raw error text of the failed receipt (`None` on success), used by the failure report to append a header line for the receipt call chain.
    pub error: Option<String>,
    // the `test.fail_kind/fail_code/fail_value` hooks read this.
    pub obs: Option<crate::vm::diag::ExitObservation>,
}

/// One buffered receipt-failure hint (F3.6; FnTrace-fs adds `obs` to defer call-chain rendering).
pub(super) struct RevertedNote {
    pub text: String,
    pub obs: Option<crate::vm::diag::ExitObservation>,
}

/// The orchestration host owns the per-test fork, every hook, the modifier
/// state machine, the guards and the lock segments. One instance per test
/// root; `Context` (with the three seam overrides) is the only VM-facing
/// surface (D-H2-1).
pub struct TestRtHost<'a> {
    chain: SimExec,
    lib_table: Vec<Address>,
    root_exit: Option<crate::vm::diag::ExitObservation>,
    names: &'a Names,
    section: &'a PreparedSection,
    /// **sole** deploy-address seed (T3 / the one address law).
    /// Seeded from the prepared section's post-prelude counters for EVERY
    /// root (fork isolation); chain-side account nonces only sequence
    /// transactions — they never mint deploy addresses. Consumed in
    /// execution order so a root's `test.deploy` addresses are identical
    /// alone or in a full pass.
    deploy_nonces: DeployCounters,
    /// Contracts deployed at runtime earlier in this root (successful
    /// `test.deploy` or `.code` loads), name → address. Participates at rung 1
    /// ("this-run deploy") of the unified address-resolution chain so an
    /// in-root deploy beats CLI `--addr`, `state.json`, `[addr]`, and fresh
    /// counters in subsequent `test.deploy` / `test.update` backfills.
    runtime_deploys: BTreeMap<String, Address>,
    /// the recorded binding tables by contract
    /// name — seeded from the prepared section's deploys (the effective
    /// table each unit compiled with: folded chain + braces) and extended by
    /// runtime `test.deploy`s. A `test.update` of one name recompiles its
    /// source against THIS table ("the bindings recorded for contract-upgrade reuse") instead of the
    /// bare section chain.
    recorded_bindings: BTreeMap<String, Vec<(String, crate::vm::fitshc::ConstOverride)>>,
    hooks: HookSigns,
    mods: Modifiers,
    default_by: String,
    fee: Amount,
    guards: GuardConfig,
    dispatch_count: u64,
    debug_mode: bool,
    verbose: bool,
    /// `--json` mode — the live output surface (test.log,
    /// print, root logs, `[ext]`) writes to stderr so stdout carries only the
    /// report document. Default off (plain mode prints to stdout).
    json_out: bool,
    file: String,
    test_id: String,
    segments: Vec<LockEntry>,
    pending_settings: Vec<String>,
    pending_advance_changes: Vec<ChangeRecord>,
    height_base: u64,
    /// failed-receipt notes buffered per root. A green run's
    /// negative tests intentionally fail receipts — their `[testrt] reverted:`
    /// lines stay silent there; the buffer flushes to stderr only when the
    /// root ultimately fails. Under `--verbose` the lines print live instead.
    reverted_notes: Vec<RevertedNote>,
    /// Source-file path compiled by a runtime `test.deploy` / `test.update` (used to build the sourcemap on failure).
    runtime_sources: Vec<PathBuf>,
    /// every receipt log of this root so far, including the
    /// logs of FAILED transactions (SimChain captures `block_logs()` before
    /// discarding the child draft). `test.expect_log` asserts against this
    /// growing set; it never alters `test.log` or the lock rendering.
    seen_logs: Vec<LogRecord>,
    /// the root's receipt history — the submitted receipt VALUE (the
    /// six-tuple `(ok, error, require_code, gas_c, gas_r, gas_s)` exactly as
    /// `main.*()` / `test.update*()` return it) paired with that receipt's
    /// logs, oldest first. `test.expect_log` with a leading receipt argument
    /// looks the LAST equal value up here and matches only within those logs.
    receipt_history: Vec<ReceiptRecord>,
    /// the codes of the most recent submit_tx (main / envelope-only
    /// / update). Test-only observation point — the rewritten two-level
    /// materialization pins assert constant-argument and variable-argument
    /// calls submit byte-identical codes through the one path.
    last_submitted_codes: Vec<u8>,
}

impl<'a> TestRtHost<'a> {
    /// the codes of the most recent submit (empty until the first).
    pub fn last_submitted_codes(&self) -> &[u8] {
        &self.last_submitted_codes
    }
}
