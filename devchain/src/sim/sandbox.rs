//! Orchestration and view calls are isolated from transaction execution.
//! Callbacks borrow the test runner only for a single root invocation.
use super::simchain::SimProfile;
use base::action::ExecFrom;
use base::ledger::Ledger;
use base::params::ParamTable;
use base::state::{StateLayer, StateRead};
use base::tx_view::{Env, ExecMode, GasMeter, LogEntry, TxView};
use base::Gas;
use field::Address;
use hvm::diag::{ExitObservation, VmDiagLevel};
use hvm::rt::Value;
use hvm::tools::ExternalLib;
use hvm::HvmConfig;
use std::sync::Arc;
use sys::{Rerr, Ret};

pub use base::state::LayeredState as ViewLayer;

pub struct FaultLayer(pub chain_policy::ChainPolicy);
impl StateRead for FaultLayer {
    fn decode_context(&self) -> chain_policy::DecodeContext<'_> {
        self.0.context()
    }
    fn get(&self, key: &[u8]) -> Ret<Option<Vec<u8>>> {
        if hvm::state::is_contract_state_key(key) {
            return Err(sys::errf!(
                "orchestration VM has no chain state view — contract state is \
                 readable only on the chain side: a test root must reach contracts \
                 indirectly through a main.<fn>() submit, never by calling the \
                 contract directly"
            ));
        }
        Err(sys::err("orchestration VM has no chain state view"))
    }
}
impl StateLayer for FaultLayer {
    fn set(&mut self, _: &[u8], _: Vec<u8>) {}
    fn del(&mut self, _: &[u8]) {}
}

#[derive(Clone)]
pub struct Sandbox {
    pub(super) profile: SimProfile,
    pub(super) root: Arc<HvmConfig>,
    pub(super) view: Arc<HvmConfig>,
}
impl Sandbox {
    pub fn run_root(
        &self,
        codes: Arc<[u8]>,
        libs: Vec<Address>,
        gas: i64,
        host: &mut dyn ExternalLib,
    ) -> (Ret<Value>, Option<ExitObservation>) {
        let mut ledger = self.ledger(
            host.height(),
            libs,
            Arc::new(FaultLayer(self.profile.address_policy.clone())),
        );
        let mut meter = GasMeter::new(gas);
        let mut vm = self.root.create_vm();
        vm.set_diag_level(VmDiagLevel::Full);
        vm.set_debug_logs(host.debug_logs());
        let result = vm.run_sandbox(&mut ledger, Gas::new(&mut meter), codes, Some(host));
        (result, vm.take_exit_observation())
    }

    /// Run an isolated capability probe with the chain's own hosts. The VM
    /// writes into a disposable layer. It cannot confer transaction authority.
    pub(super) fn probe(
        &self,
        shared: &Arc<HvmConfig>,
        height: u64,
        state: Arc<dyn StateRead>,
        caller: Address,
        codes: Arc<[u8]>,
        gas: i64,
    ) -> Ret<Value> {
        let mut ledger = self.ledger(height, vec![caller], state);
        let mut meter = GasMeter::new(gas);
        shared
            .create_vm()
            .run_sandbox(&mut ledger, Gas::new(&mut meter), codes, None)
    }

    pub(super) fn run_view(
        &self,
        height: u64,
        state: Arc<dyn StateRead>,
        codes: Arc<[u8]>,
        target: Address,
    ) -> Ret<Value> {
        let mut ledger = self.ledger(
            height,
            vec![
                self.profile
                    .address_policy
                    .account_address([0; Address::SIZE]),
                target,
            ],
            state,
        );
        let mut meter = GasMeter::new(i64::MAX / 4);
        self.view
            .create_vm()
            .run_sandbox(&mut ledger, Gas::new(&mut meter), codes, None)
    }

    fn ledger(&self, height: u64, libs: Vec<Address>, state: Arc<dyn StateRead>) -> SandboxLedger {
        let mut env = self.profile.env(height, None);
        // Local tools may impose a host deadline. Replay never consults it.
        env.mode = ExecMode::Pending;
        env.tx.ty = 3;
        env.tx.addrs = libs;
        SandboxLedger {
            env,
            params: self.profile.params.clone(),
            state: ViewLayer::new(state),
            from: ExecFrom::Call,
        }
    }
}

struct SandboxLedger {
    env: Env,
    params: Arc<ParamTable>,
    state: ViewLayer,
    from: ExecFrom,
}

impl TxView for SandboxLedger {
    fn env(&self) -> &Env {
        &self.env
    }
    fn params(&self) -> &ParamTable {
        &self.params
    }
    fn logs(&self) -> &[LogEntry] {
        &[]
    }
    fn exec_from(&self) -> ExecFrom {
        self.from
    }
}
impl Ledger for SandboxLedger {
    fn layer(&mut self) -> &mut dyn StateLayer {
        &mut self.state
    }
    fn begin_ast(&mut self) -> Rerr {
        Err(sys::err("sandbox has no transaction"))
    }
    fn end_ast(&mut self, _: bool) -> Rerr {
        Err(sys::err("sandbox has no transaction"))
    }
    fn emit_log(&mut self, _: &str, _: &[u8]) {}
    fn set_exec_from(&mut self, from: ExecFrom) {
        self.from = from;
    }
    fn check_sign(&mut self, _: &Address) -> Rerr {
        Err(sys::err("sandbox has no transaction signatures"))
    }
}
