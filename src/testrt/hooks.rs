// ---------------------------------------------------------------------------
// The hook table: the one `test.*` surface ledger (HOOK_NAMES) and
// its selector derivation (HookSigns) — adding a hook = one row here + one
// `dispatch` arm in `super::dispatch`.
// ---------------------------------------------------------------------------

use crate::vm::calc_func_sign;

/// Hook names of the `test.*` surface — THE one table (the retired
/// per-hook struct fields were replaced by this list; all 20 hooks of C-7
/// stay, F8.10 adds `submit`). The selector is always
/// `calc_func_sign(name)` (the 4-byte method signature), so this list also
/// defines the dispatch authority; adding a hook = one row here + one
/// `dispatch` arm. The frontend validates `test.<ident>` calls against this
/// list (F8.3 did-you-mean).
///
/// Merge (× /): the table stays the single source of
/// truth and the newer hooks join it — `fee` (`test.fee`),
/// `expect_log` (`test.expect_log`), `advance_to` (`test.advance_to`);
/// `update` (`test.update`) and the six `attach_transfer*` same-tx
/// transfers (`unlock` is the P2SH prove).
/// `view_raw` joins (raw-selector read; `view` itself now always
/// resolves its 4-byte-or-longer name by UTF-8 name).
/// GP-T456 `update_payload` is retired — `test.update` covers every
/// real scenario.
/// `storage` joins — the persistent-KV read symmetric to `set_storage`
/// (same target/key space, same value encoding); the table's length is `HOOK_NAMES.len()`.
pub(crate) const HOOK_NAMES: &[&str] = &[
    "deploy",
    "advance",
    "advance_to",
    "by",
    "signers",
    "gas",
    // the per-tx fee setter.
    "fee",
    "message",
    "blob",
    "set_hac",
    "set_sat",
    "set_asset",
    "set_diamonds",
    "set_storage",
    // the persistent-KV read symmetric to `set_storage` — same
    // target/key space, same value encoding.
    "storage",
    "balance_hac",
    "balance_sat",
    "balance_fungible",
    "balance_diamonds",
    "view",
    // the raw-selector sibling of `view` — arg 1 is the exact
    // 4-byte selector, never interpreted as a UTF-8 name.
    "view_raw",
    "height",
    "log",
    // log receipts the root expects (a pass/fail assertion).
    "expect_log",
    // O4 (orchestration §1.5): the structured failure facts of a
    // submitted receipt — `fail_kind` / `fail_code` / `fail_value`. The
    // lookup is the `expect_log` law (by the receipt's first six tuple
    // items, last equal wins); nil = the transaction succeeded or never
    // reached a VM entry. Adding the rows here is the whole syntax change —
    // the frontend validates against this table (check_hook_names).
    "fail_kind",
    "fail_code",
    "fail_value",
    "fail_cause",
    "fail_stage",
    "fail_host",
    "new_tx",
    // the inline envelope primitive (additive; the draft form stays).
    "submit",
    // contract update (N1) — the source-stem form. (The
    // raw-payload `update_payload` form is retired, GP-T456 T5.)
    "update",
    // same-tx transfers (N2) — before / after the main call.
    "attach_transfer",
    "attach_transfer_sat",
    "attach_transfer_asset",
    "attach_transfer_post",
    "attach_transfer_sat_post",
    "attach_transfer_asset_post",
    "unlock",
];

/// Hook selector table (P4: 4-byte `calc_func_sign` of the method name),
/// driven by [`HOOK_NAMES`] — one row per hook, no duplicated fields.
pub(super) struct HookSigns {
    pub(super) selectors: Vec<[u8; 4]>,
}

impl HookSigns {
    pub(super) fn new() -> Self {
        HookSigns {
            selectors: HOOK_NAMES.iter().map(|name| calc_func_sign(name)).collect(),
        }
    }

    /// The hook name of a selector (`"??"` for an unknown selector — the
    /// unknown-hook error keeps the historical text).
    pub(super) fn name_of(&self, selector: &[u8; 4]) -> &'static str {
        self.selectors
            .iter()
            .position(|s| s == selector)
            .map(|i| HOOK_NAMES[i])
            .unwrap_or("??")
    }
}
