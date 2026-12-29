//! One submitted transaction per simulated block. The clock advances even
//! on rejection. Only a fully settled block publishes a new immutable head.
use super::sandbox::Sandbox;
pub use super::setup::{parse_fitsh_literal, parse_state_json, SimBalanceSetup, SimStateSetup};
use super::setup::{write_diamond_holdings, write_setup_asset_meta, write_setup_balance};
use crate::configured::{Executable, Network};
use crate::execution::{bind, Hosts};
use base::consensus::MintParams;
use base::corestate::{CoreState, CoreStateRead};
use base::params::ParamTable;
use base::state::{StateLayer, StateRead};
use base::tx_view::{Env, LogEntry, ProtocolRules};
use base::types::{TxProtocol, TxSign};
use base::upgrade::UpgradeFlags;
use base::{StandardTxOf, TxOf, TxRefOf};
use engine::overlay::BlockOverlayWrite;
pub use engine::simulation::Write as SimWrite;
use engine::simulation::{Attempt, Memory};
use engine::state::StateOverlay;
use field::{Address, Amount, Hash};
use hvm::diag::{ExitKind, ExitObservation, VmDiagLevel};
use hvm::gas::{GasBuckets, GasExtra};
use hvm::rt::{ContractAddress, ContractSto, SpaceCap, Value, ValueKey};
use hvm::state::{encode_ctrt_kv_slot, ContractKvVerdict, VMState, VMStateRead, ValueSto};
use hvm::{HvmConfig, HvmTx};
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;
use sys::{Account, Rerr, Ret};

pub const SIM_TIMESTAMP_ORIGIN: u64 = 1_700_000_000;
pub const SIM_CALLER_NAME: &str = "caller";
pub const SIM_CALLER_PASSPHRASE: &str = "fitshc-caller";

#[derive(Clone)]
pub struct SimProfile {
    pub chain_id: u32,
    pub mint_params: MintParams,
    pub address_policy: chain_policy::ChainPolicy,
    pub(super) params: Arc<ParamTable>,
    pub(super) limits: [u8; 3],
    flags: fn(u64) -> UpgradeFlags,
    rules: fn(u64) -> ProtocolRules,
}

impl SimProfile {
    /// Preserve the original Env defaults for callers without a target chain.
    /// New simulations should select their chain explicitly with `for_chain`.
    pub fn new(
        params: ParamTable,
        limits: [u8; 3],
        address_policy: chain_policy::ChainPolicy,
    ) -> Self {
        Self::for_chain(0, MintParams::default(), params, limits, address_policy)
    }

    /// Use the same identity and mint limits for transactions, views and test roots.
    pub fn for_chain(
        chain_id: u32,
        mint_params: MintParams,
        params: ParamTable,
        limits: [u8; 3],
        address_policy: chain_policy::ChainPolicy,
    ) -> Self {
        Self {
            chain_id,
            mint_params,
            address_policy,
            params: Arc::new(params),
            limits,
            flags: |_| UpgradeFlags(u64::MAX),
            rules: |_| ProtocolRules::default(),
        }
    }

    pub fn with_address_policy(mut self, policy: chain_policy::ChainPolicy) -> Self {
        self.address_policy = policy;
        self
    }
    pub fn with_rules(
        mut self,
        flags: fn(u64) -> UpgradeFlags,
        rules: fn(u64) -> ProtocolRules,
    ) -> Self {
        self.flags = flags;
        self.rules = rules;
        self
    }

    pub(super) fn env(&self, height: u64, author: Option<Address>) -> Env {
        Env {
            chain_id: self.chain_id,
            mint_params: self.mint_params,
            height,
            block_author: author,
            flags: (self.flags)(height),
            protocol_rules: (self.rules)(height),
            address_policy: self.address_policy.clone(),
            ..Env::new(self.address_policy.clone())
        }
    }
}

/// Stage at which the transaction attempt stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailureStage {
    Signing,
    Budget,
    Transaction,
    Vm,
    Host,
    Settlement,
    Commit,
}

impl FailureStage {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Signing => "signing",
            Self::Budget => "budget",
            Self::Transaction => "transaction",
            Self::Vm => "vm",
            Self::Host => "host",
            Self::Settlement => "settlement",
            Self::Commit => "commit",
        }
    }
}

/// Structured classification of the outer error. A VM failure may also have
/// an exit observation containing the innermost entry and original host error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimFailure {
    pub stage: FailureStage,
    pub kind: ExitKind,
    pub code: u16,
    pub origin: u8,
    pub class: Option<&'static str>,
}

impl SimFailure {
    pub(super) fn classify(stage: FailureStage, error: &sys::Error) -> Self {
        Self {
            stage,
            kind: ExitKind::of(error),
            code: error.code,
            origin: error.origin,
            class: error.class(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct SimReceipt {
    pub failure: Option<SimFailure>,
    pub tx_id: Hash,
    pub height: u64,
    pub timestamp: u64,
    pub success: bool,
    pub error: Option<String>,
    pub logs: Vec<LogEntry>,
    pub writes: Vec<SimWrite>,
    /// All measured VM gas, including failed entries and deferred callbacks.
    pub gas_buckets: GasBuckets,
    /// Successful outer entries only, for comparing historical simulator locks.
    pub successful_call_gas: GasBuckets,
    pub exit_obs: Option<ExitObservation>,
}
impl SimReceipt {
    fn new(tx_id: Hash, height: u64, timestamp: u64) -> Self {
        Self {
            tx_id,
            height,
            timestamp,
            success: false,
            failure: None,
            error: None,
            logs: Vec::new(),
            writes: Vec::new(),
            gas_buckets: GasBuckets::default(),
            successful_call_gas: GasBuckets::default(),
            exit_obs: None,
        }
    }

    fn reject(&mut self, stage: FailureStage, error: sys::Error) {
        self.failure = Some(SimFailure::classify(stage, &error));
        self.error = Some(error.to_string());
    }

    pub fn expect_success(&self) -> &Self {
        assert!(
            self.success,
            "transaction {:?} at height {} failed: {:?}",
            self.tx_id, self.height, self.error
        );
        self
    }

    pub fn expect_error_contains(&self, needle: &str) -> &Self {
        match &self.error {
            Some(message) if message.contains(needle) => self,
            Some(message) => panic!("transaction error {message:?} does not contain {needle:?}"),
            None => panic!(
                "transaction {:?} succeeded; expected error containing {needle:?}",
                self.tx_id
            ),
        }
    }
}

#[derive(Clone)]
pub struct SimChainFor<S: Executable> {
    spec: std::marker::PhantomData<S>,
    head: Memory,
    shared: Arc<HvmConfig>,
    sandbox: Sandbox,
    height: u64,
    origin_height: u64,
    author: Address,
    timestamp: u64,
    deploy_nonces: HashMap<Address, u32>,
    accounts: HashMap<String, Account>,
    debug_logs: bool,
    diag_level: VmDiagLevel,
}
#[cfg(feature = "mainnet")]
pub type SimChain = SimChainFor<crate::configured::Fitsh>;

impl<S: Executable> SimChainFor<S> {
    /// Use exactly the persistent development network's policy, parameters and host bindings.
    pub fn for_network(policy: chain_policy::ChainPolicy) -> Ret<Self> {
        Self::new(
            SimProfile::for_chain(
                S::CHAIN_ID,
                S::mint_params(),
                S::params()?,
                S::LIMITS,
                policy,
            )
            .with_rules(S::flags_at, S::rules_at),
        )
    }
    pub fn new(profile: SimProfile) -> Ret<Self> {
        hvm::validate_params(&profile.params)?;
        let bindings = S::bindings()?;
        let shared = bind(
            &profile.params,
            profile.limits,
            &bindings,
            profile.address_policy.clone(),
            Hosts::Diagnostic,
        )?;
        let root = bind(
            &profile.params,
            profile.limits,
            &bindings,
            profile.address_policy.clone(),
            Hosts::Sandbox("orchestration VM"),
        )?;
        let view = bind(
            &profile.params,
            profile.limits,
            &bindings,
            profile.address_policy.clone(),
            Hosts::Sandbox("view context"),
        )?;
        let mut chain = Self {
            spec: std::marker::PhantomData,
            author: profile.address_policy.account_address([0; Address::SIZE]),
            head: Memory::new(profile.address_policy.context()),
            shared,
            sandbox: Sandbox {
                profile,
                root,
                view,
            },
            height: 0,
            origin_height: 0,
            timestamp: SIM_TIMESTAMP_ORIGIN,
            deploy_nonces: HashMap::new(),
            accounts: HashMap::new(),
            debug_logs: false,
            diag_level: VmDiagLevel::Full,
        };
        chain.register_account(SIM_CALLER_NAME, SIM_CALLER_PASSPHRASE)?;
        Ok(chain)
    }

    pub fn with_state_json(
        json: &str,
        names: &HashMap<String, Address>,
        profile: SimProfile,
    ) -> Ret<Self> {
        let setup = parse_state_json(json, names, profile.address_policy.context())?;
        let mut chain = Self::new(profile)?;
        chain.apply_state_setup(&setup)?;
        Ok(chain)
    }

    pub fn with_state_json_at(
        json: &str,
        names: &HashMap<String, Address>,
        base_height: u64,
        profile: SimProfile,
    ) -> Ret<Self> {
        let mut chain = Self::new(profile)?;
        chain.apply_state_setup_at(
            &parse_state_json(json, names, chain.sandbox.profile.address_policy.context())?,
            base_height,
        )?;
        Ok(chain)
    }

    pub fn apply_state_setup(&mut self, setup: &SimStateSetup) -> Rerr {
        self.apply_state_setup_at(setup, setup.height)
    }

    pub fn apply_state_setup_at(&mut self, setup: &SimStateSetup, at: u64) -> Rerr {
        self.env_write_block(|draft| {
            for meta in &setup.asset_metas {
                write_setup_asset_meta(draft, meta)?;
            }
            for (addr, balance) in &setup.balances {
                write_setup_balance(draft, addr, balance)?;
            }
            let periods = SpaceCap::new(at).storage_live_max_periods;
            for (addr, entries) in &setup.storage {
                for (key, value) in entries {
                    write_contract_kv_slot(draft, addr, key, value, at, periods, 0)?;
                }
            }
            Ok(())
        })?;
        self.height = at;
        self.origin_height = setup.height;
        self.author = setup.author;
        Ok(())
    }

    pub fn set_asset_meta(&mut self, smelt: &field::AssetSmelt) -> Rerr {
        self.env_write_block(|draft| write_setup_asset_meta(draft, smelt))
    }
    pub fn fork(&self) -> Self {
        self.clone()
    }
    pub fn sandbox(&self) -> Sandbox {
        self.sandbox.clone()
    }
    /// Inspect a call result without interpreting nonzero integers as a
    /// transaction revert. Discard all writes, logs and transient VM state.
    pub fn probe(&self, codes: Arc<[u8]>, caller: Address, gas: i64) -> Ret<Value> {
        if gas <= 0 {
            return Err(sys::errf!("probe gas must be positive"));
        }
        self.sandbox.probe(
            &self.shared,
            self.height,
            self.read_view(),
            caller,
            codes,
            gas,
        )
    }
    pub fn run_view(&self, codes: Arc<[u8]>, target: Address) -> Ret<Value> {
        self.sandbox
            .run_view(self.height, self.read_view(), codes, target)
    }
    pub fn read_view(&self) -> Arc<dyn StateRead> {
        Arc::new(self.head.clone())
    }
    pub fn state_get(&self, key: &[u8]) -> Ret<Option<Vec<u8>>> {
        self.head.get(key)
    }
    pub fn balance(&self, addr: &Address) -> Ret<Option<field::Balance>> {
        CoreStateRead::wrap(&self.head).balance(addr)
    }

    pub fn disk_entries(&self) -> Vec<(Vec<u8>, Vec<u8>)> {
        self.head
            .entries()
            .map(|(k, v)| (k.to_vec(), v.to_vec()))
            .collect()
    }

    pub fn alloc_timestamp(&mut self) -> u64 {
        self.take_timestamp()
    }

    pub fn set_next_timestamp(&mut self, ts: u64) {
        self.timestamp = ts;
    }
    pub fn height(&self) -> u64 {
        self.height
    }
    pub fn origin_height(&self) -> u64 {
        self.origin_height
    }
    pub fn author(&self) -> Address {
        self.author
    }
    pub fn next_timestamp(&self) -> u64 {
        self.timestamp
    }

    pub fn set_debug_logs(&mut self, on: bool) {
        self.debug_logs = on;
    }

    pub fn debug_logs(&self) -> bool {
        self.debug_logs
    }

    pub fn set_diag_level(&mut self, level: VmDiagLevel) {
        self.diag_level = level;
    }

    pub fn diag_level(&self) -> VmDiagLevel {
        self.diag_level
    }
    pub fn state_root(&self) -> Hash {
        let mut stuff = Vec::new();
        for (key, value) in self.disk_entries() {
            stuff.extend_from_slice(&(key.len() as u32).to_be_bytes());
            stuff.extend_from_slice(&key);
            stuff.extend_from_slice(&(value.len() as u32).to_be_bytes());
            stuff.extend_from_slice(&value);
        }
        Hash::from(sys::calculate_hash(stuff))
    }

    pub fn address_policy(&self) -> chain_policy::ChainPolicy {
        self.sandbox.profile.address_policy.clone()
    }

    pub fn register_account(&mut self, name: &str, passphrase: &str) -> Ret<Address> {
        let account = Account::create_by(passphrase)?;
        let address = self
            .sandbox
            .profile
            .address_policy
            .account_address(*account.address());
        self.accounts.insert(name.to_string(), account);
        Ok(address)
    }

    pub fn account(&self, name: &str) -> Option<&Account> {
        self.accounts.get(name)
    }

    pub fn account_address(&self, name: &str) -> Ret<Address> {
        self.accounts
            .get(name)
            .map(|acc| {
                self.sandbox
                    .profile
                    .address_policy
                    .account_address(*acc.address())
            })
            .ok_or_else(|| sys::Error::fault(format!("sim account '{}' not registered", name)))
    }

    pub fn caller(&self) -> &Account {
        self.accounts
            .get(SIM_CALLER_NAME)
            .expect("built-in caller account")
    }

    pub fn contract_address(
        deployer: &Address,
        nonce: u32,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<ContractAddress> {
        ContractAddress::calculate(deployer, &field::Uint4::from(nonce), policy)
    }

    pub fn peek_deploy_address(&self, deployer: &Address) -> Ret<ContractAddress> {
        let nonce = self.deploy_nonces.get(deployer).copied().unwrap_or(0) + 1;
        Self::contract_address(deployer, nonce, &self.sandbox.profile.address_policy)
    }

    pub fn take_deploy_nonce(&mut self, deployer: &Address) -> u32 {
        let nonce = self.deploy_nonces.get(deployer).copied().unwrap_or(0) + 1;
        self.deploy_nonces.insert(*deployer, nonce);
        nonce
    }

    fn take_timestamp(&mut self) -> u64 {
        let stamp = self.timestamp;
        self.timestamp = stamp
            .checked_add(1)
            .expect("sim timestamp counter overflow");
        stamp
    }
    pub fn stamp_and_sign(
        &mut self,
        tx: &mut StandardTxOf<S>,
        by: &Account,
        signers: &[&Account],
    ) -> Rerr {
        let mut builder = base::types::TxBuilder::from_transaction(TxOf::<S>::Standard(tx.clone()));
        builder.set_timestamp(self.take_timestamp())?;
        builder.fill_sign_account(by, &self.sandbox.profile.address_policy)?;
        for signer in signers {
            builder.fill_sign_account(signer, &self.sandbox.profile.address_policy)?;
        }
        if let TxOf::<S>::Standard(stamped) = builder.build() {
            *tx = stamped;
        }
        Ok(())
    }

    pub fn execute_signed(
        &mut self,
        mut tx: StandardTxOf<S>,
        by: &Account,
        signers: &[&Account],
    ) -> SimReceipt {
        if let Err(error) = self.stamp_and_sign(&mut tx, by, signers) {
            let mut receipt = SimReceipt::new(tx.id(), self.height, tx.timestamp().value());
            receipt.reject(FailureStage::Signing, error);
            return receipt;
        }
        self.execute_standard(tx)
    }
    pub fn execute_standard(&mut self, tx: StandardTxOf<S>) -> SimReceipt {
        let id = tx.id();
        let time = tx.timestamp().value();
        match TxRefOf::<S>::from_transaction(
            TxOf::<S>::Standard(tx),
            self.sandbox.profile.address_policy.context(),
        ) {
            Ok(tx) => self.execute_tx(tx),
            Err(e) => {
                let mut receipt = SimReceipt::new(id, self.height, time);
                receipt.reject(FailureStage::Transaction, e);
                receipt
            }
        }
    }
    pub fn execute_tx(&mut self, tx: TxRefOf<S>) -> SimReceipt {
        self.block(tx, self.author)
    }

    fn block(&mut self, tx: TxRefOf<S>, author: Address) -> SimReceipt {
        self.height += 1;
        let mut receipt = SimReceipt::new(tx.id(), self.height, tx.tx().timestamp().value());
        let mut ext = HvmTx::new(Arc::clone(&self.shared));
        ext.set_debug_logs(self.debug_logs);
        ext.set_diag_level(self.diag_level);
        let observation = ext.observe();
        let mut stage = FailureStage::Budget;
        let outcome = self.execute_block(&tx, author, ext, &mut receipt, &mut stage);
        let measured = observation.take();
        receipt.gas_buckets = measured.gas;
        receipt.successful_call_gas = measured.successful_call_gas;
        let outcome = outcome.and_then(|state| {
            stage = FailureStage::Commit;
            self.head.publish(state)
        });
        match outcome {
            Ok(writes) => {
                receipt.writes = writes;
                receipt.success = true;
            }
            Err(err) => {
                // Failed transactions expose their surviving diagnostic logs.
                // Successful transactions publish logs only with their block.
                if matches!(stage, FailureStage::Settlement | FailureStage::Commit) {
                    receipt.logs.clear();
                }
                // Rollback or transaction settlement can replace a VM error.
                // Keep the VM observation only when its error remains primary.
                if stage == FailureStage::Transaction
                    && measured
                        .failure
                        .as_ref()
                        .map(|e| SimFailure::classify(FailureStage::Vm, e))
                        == Some(SimFailure::classify(FailureStage::Vm, &err))
                {
                    receipt.exit_obs = measured.exit;
                    stage = if receipt
                        .exit_obs
                        .as_ref()
                        .is_some_and(|obs| obs.host.is_some())
                    {
                        FailureStage::Host
                    } else {
                        FailureStage::Vm
                    };
                }
                receipt.reject(stage, err);
            }
        }
        receipt
    }

    fn execute_block(
        &self,
        tx: &TxRefOf<S>,
        author: Address,
        ext: HvmTx,
        receipt: &mut SimReceipt,
        stage: &mut FailureStage,
    ) -> Ret<Box<dyn StateOverlay>> {
        let profile = &self.sandbox.profile;
        let mut draft = self.head.fork();
        self.shared.begin_block(
            &mut BlockOverlayWrite::new(&mut *draft, self.sandbox.profile.address_policy.context()),
            self.height,
        )?;
        *stage = FailureStage::Transaction;
        let env = profile.env(self.height, Some(author));
        let mut failure_logs = Vec::new();
        let result = engine::simulation::execute_tx_with_failure_logs::<Network<S>>(
            draft,
            tx,
            env,
            &profile.params,
            &protocol::exec::RejectDuplicateTxs,
            ext,
            &mut failure_logs,
        );
        let (state, logs) = match result {
            Ok(Attempt::Applied { state, logs, .. }) => (Ok(state), logs),
            Ok(Attempt::Rejected { error, logs }) => (Err(error), logs),
            Err(error) => (Err(error), failure_logs),
        };
        receipt.logs = logs;
        let mut state = state?;
        *stage = FailureStage::Settlement;
        let mut layer = BlockOverlayWrite::new(&mut *state, profile.address_policy.context());
        self.shared.end_block(&mut layer, self.height, false)?;
        let fee = tx.tx().fee_got();
        if fee.is_positive() {
            base::corestate::hac_add(&mut layer, &author, &fee)?;
        }
        Ok(state)
    }

    pub fn advance(&mut self, blocks: u64, by: Option<Address>) -> Ret<Vec<SimReceipt>> {
        let mut receipts = Vec::new();
        self.advance_each(blocks, by, |receipt| receipts.push(receipt))?;
        Ok(receipts)
    }

    /// Stream the prelude receipts into one ordered change set. The runner
    /// needs the first and final values only, even across long height jumps.
    pub fn advance_net(&mut self, blocks: u64, by: Option<Address>) -> Ret<Vec<SimWrite>> {
        let mut changes = BTreeMap::<Vec<u8>, SimWrite>::new();
        self.advance_each(blocks, by, |receipt| {
            for write in receipt.writes {
                if let Some(first) = changes.get_mut(&write.key) {
                    first.value = write.value;
                } else {
                    changes.insert(write.key.clone(), write);
                }
            }
        })?;
        Ok(changes
            .into_values()
            .filter(|w| w.before != w.value)
            .collect())
    }

    fn advance_each(
        &mut self,
        blocks: u64,
        by: Option<Address>,
        mut accept: impl FnMut(SimReceipt),
    ) -> Rerr {
        let rewards = self
            .sandbox
            .profile
            .params
            .get_shared::<protocol::params::RewardTable>()?;
        let author = by.unwrap_or(self.author);
        // A sealed prelude has no timestamp or height. Consecutive blocks
        // paying the same reward can reuse it, while settling each block.
        let mut cached: Option<(u64, TxRefOf<S>)> = None;
        for _ in 0..blocks {
            let reward = rewards.reward_at(self.height + 1)?;
            let tx = match &cached {
                Some((prev, tx)) if *prev == reward => tx.clone(),
                _ => {
                    let prelude = S::prelude(author, Amount::mei(reward))?;
                    let tx = TxRefOf::<S>::from_transaction(
                        TxOf::<S>::Prelude(prelude),
                        self.sandbox.profile.address_policy.context(),
                    )?;
                    cached = Some((reward, tx.clone()));
                    tx
                }
            };
            let receipt = self.block(tx, author);
            if let Some(error) = receipt.error {
                return Err(sys::err(error));
            }
            accept(receipt);
        }
        Ok(())
    }

    fn env_write_block(&mut self, write: impl FnOnce(&mut dyn StateLayer) -> Rerr) -> Rerr {
        let mut draft = self.head.fork();
        write(&mut BlockOverlayWrite::new(
            &mut *draft,
            self.sandbox.profile.address_policy.context(),
        ))?;
        self.head.publish(draft)?;
        Ok(())
    }

    pub fn set_balance_hac(&mut self, addr: &Address, hac: Amount) -> Rerr {
        self.mutate_balance(addr, |balance| {
            balance.hacash = hac;
            Ok(())
        })
    }

    pub fn set_balance_sat(&mut self, addr: &Address, sat: u64) -> Rerr {
        self.mutate_balance(addr, |balance| {
            balance.satoshi = field::SatoshiAuto::from_satoshi(&field::Satoshi::from(sat))?;
            Ok(())
        })
    }

    pub fn set_balance_assets(&mut self, addr: &Address, assets: &[(u64, u64)]) -> Rerr {
        self.mutate_balance(addr, |balance| {
            for (serial, amount) in assets {
                balance.asset_set(field::AssetAmt {
                    serial: field::Fold64::from(*serial)?,
                    amount: field::Fold64::from(*amount)?,
                })?;
            }
            Ok(())
        })
    }

    pub fn set_balance_diamonds(&mut self, addr: &Address, names: &[&str]) -> Rerr {
        let owned: Vec<field::DiamondName> = names
            .iter()
            .map(|name| field::DiamondName::from_readable(name.as_bytes()))
            .collect::<Ret<_>>()?;
        self.env_write_block(|draft| {
            let mut state = CoreState::wrap(draft);
            let balance = state.balance(addr)?.unwrap_or_default();
            let balance = write_diamond_holdings(&mut state, addr, &owned, balance)?;
            state.balance_set(addr, &balance.checked()?);
            Ok(())
        })
    }

    fn mutate_balance(
        &mut self,
        addr: &Address,
        change: impl FnOnce(&mut field::Balance) -> Rerr,
    ) -> Rerr {
        self.env_write_block(|draft| {
            let mut state = CoreState::wrap(draft);
            let mut balance = state.balance(addr)?.unwrap_or_default();
            change(&mut balance)?;
            state.balance_set(addr, &balance.checked()?);
            Ok(())
        })
    }

    pub fn set_contract_kv(&mut self, contract: &Address, key: Value, value: Value) -> Rerr {
        let height = self.height;
        let cap = SpaceCap::new(height);
        let periods = cap.storage_live_max_periods;
        self.set_contract_kv_with_periods(contract, key, value, periods)
    }

    pub fn set_contract_kv_with_periods(
        &mut self,
        contract: &Address,
        key: Value,
        value: Value,
        periods: u64,
    ) -> Rerr {
        self.write_contract_kv_raw(contract, key, value, periods, 0)
    }

    pub fn write_contract_kv_raw(
        &mut self,
        contract: &Address,
        key: Value,
        value: Value,
        live_periods: u64,
        recover_periods: u64,
    ) -> Rerr {
        let height = self.height;
        self.env_write_block(|draft| {
            write_contract_kv_slot(
                draft,
                contract,
                &key,
                &value,
                height,
                live_periods,
                recover_periods,
            )
        })
    }

    pub fn get_contract_kv(&self, contract: &Address, key: &Value) -> Ret<ContractKvRead> {
        let view = self.read_view();
        let cap = SpaceCap::new(self.height);
        let verdict = VMStateRead::wrap(view.as_ref())
            .contract_kv_verdict(
                storage_value_base_size(self.height),
                &cap,
                self.height,
                contract,
                key,
            )
            .map_err(|e| sys::Error::fault(format!("contract kv read failed: {}", e)))?;
        Ok(match verdict {
            ContractKvVerdict::Nil => ContractKvRead::Absent,
            ContractKvVerdict::Active(v) => ContractKvRead::Active(v),
            ContractKvVerdict::Recoverable(v) => ContractKvRead::Recoverable(v),
        })
    }

    pub fn load_contract_code(&mut self, address: &ContractAddress, code: &[u8]) -> Rerr {
        let (sto, used) =
            field::Decode::decode(code, self.sandbox.profile.address_policy.context())
                .map_err(|e| sys::Error::fault(format!("contract .code decode failed: {}", e)))?;
        if used != code.len() {
            return Err(sys::errf!(
                "contract .code has {} trailing bytes",
                code.len() - used
            ));
        }
        self.load_contract_sto(address, &sto)
    }

    pub fn load_contract_sto(&mut self, address: &ContractAddress, sto: &ContractSto) -> Rerr {
        self.env_write_block(|draft| {
            VMState::wrap(draft).contract_set_sync_edition(address, sto);
            Ok(())
        })
    }

    pub fn contract_sto(&self, address: &ContractAddress) -> Ret<Option<ContractSto>> {
        VMStateRead::wrap(self.read_view().as_ref())
            .contract(address)
            .map_err(|e| sys::Error::fault(format!("contract read failed: {}", e)))
    }
}
fn write_contract_kv_slot(
    layer: &mut dyn StateLayer,
    contract: &Address,
    key: &Value,
    value: &Value,
    height: u64,
    live_periods: u64,
    recover_periods: u64,
) -> Rerr {
    let key_bytes = key
        .extract_key_bytes()
        .map_err(|e| sys::Error::fault(format!("storage key invalid: {}", e)))?;
    let slot = encode_ctrt_kv_slot(contract.as_ref(), &key_bytes);
    // `numeric_state_key(KEY_CONTRACT_KV, ValueKey)` == prefix + raw slot bytes.
    let unit = value
        .can_get_size()
        .map_err(|e| sys::Error::fault(format!("storage value invalid: {}", e)))?
        as u64
        + storage_value_base_size(height);
    let cap = SpaceCap::new(height);
    let credit = |periods: u64, what: &'static str| -> Ret<u64> {
        let blocks = periods
            .checked_mul(cap.storage_period)
            .ok_or_else(|| sys::Error::fault("storage rent blocks overflow"))?;
        unit.checked_mul(blocks)
            .filter(|credit| *credit <= u32::MAX as u64)
            .ok_or_else(|| sys::Error::fault(what))
    };
    let live_credit = credit(live_periods, "storage live credit overflow")?;
    let recover_credit = credit(recover_periods, "storage recover credit overflow")?;

    VMState::wrap(layer).ctrtkvdb_set(
        &ValueKey::from(slot),
        &ValueSto {
            charge: field::BlockHeight::from(height),
            live_credit: field::Uint4::from(live_credit as u32),
            recover_credit: field::Uint4::from(recover_credit as u32),
            data: value.clone(),
        },
    );
    Ok(())
}

fn storage_value_base_size(height: u64) -> u64 {
    GasExtra::new(height, 0, 0, 0).storege_value_base_size as u64
}
#[derive(Debug, Clone, PartialEq)]
pub enum ContractKvRead {
    /// No slot on disk, or the rent settled to zero (fully expired) — the
    /// contract-side read returns Nil for both.
    Absent,
    /// Live credit remains: the value every contract `storage.get` sees.
    Active(Value),
    /// Live credit burnt, recover credit remains: a contract read faults
    /// `StorageNotActive` here; the bytes are still on disk.
    Recoverable(Value),
}
