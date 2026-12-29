// Guards  — all configurable, all error-not-truncate
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct GuardConfig {
    /// Orchestration-VM instruction budget (the sandbox gas).
    pub gas_budget: i64,
    /// message size cap (wire BytesW1 ceiling).
    pub message_max: usize,
    /// blob size cap (wire BytesW2 ceiling).
    pub blob_max: usize,
    /// Total external-dispatch cap (counts every hook dispatch, run/deploy
    /// included — the transaction-count backstop, §3.4.8).
    pub dispatch_cap: u64,
}

impl Default for GuardConfig {
    fn default() -> Self {
        GuardConfig {
            gas_budget: 1 << 30,
            message_max: u8::MAX as usize,
            blob_max: u16::MAX as usize,
            dispatch_cap: 10_000,
        }
    }
}
