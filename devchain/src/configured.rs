//! The development chain over the configured Engine and Chain.

use base::consensus::MintParams;
use base::params::ParamTable;
use base::state::StateLayer;
#[cfg(feature = "execute")]
use base::state::StateRead;
use base::tx_view::ProtocolRules;
use base::upgrade::{UpgradeFlags, UpgradeSchedule};
use engine::{genesis::GenesisRows, EngineConfig};
use field::Amount;
use hvm_address::VmPolicyExt as _;
#[cfg(feature = "execute")]
use std::sync::Arc;
#[cfg(feature = "execute")]
use sys::Rerr;
use sys::Ret;

use crate::{dev_block_hash, dev_producer, devcons, PRELUDE_AMOUNT};
use base::{BlockRefOf, ProtocolTypes};

/// Static network identity, wire types and execution hooks for the persistent
/// engine and simulator. A chain may deliberately reuse another chain's ABI.
pub trait DevSpec: ProtocolTypes + Send + Sync + Clone + 'static {
    const CHAIN_ID: u32;
    const LIMITS: [u8; 3];
    fn mint_params() -> MintParams;
    fn params() -> Ret<ParamTable>;
    fn prelude(author: field::Address, reward: Amount) -> Ret<Self::Prelude>;
    fn flags_at(height: u64) -> UpgradeFlags {
        UpgradeSchedule::default().flags_at(height)
    }
    fn rules_at(_: u64) -> ProtocolRules {
        ProtocolRules::default()
    }
    #[cfg(feature = "execute")]
    fn bindings() -> Ret<Bindings>;
}

#[cfg(feature = "execute")]
pub use crate::execution::Bindings;

#[cfg(feature = "mainnet")]
#[derive(Clone)]
pub struct Fitsh;

#[cfg(feature = "mainnet")]
impl DevSpec for Fitsh {
    const CHAIN_ID: u32 = crate::DEV_CHAIN_ID;
    const LIMITS: [u8; 3] = devcons::DEV_GAS_LIMITS;
    fn mint_params() -> MintParams {
        devcons::mint_params()
    }
    fn params() -> Ret<ParamTable> {
        Ok(devcons::param_table())
    }
    fn prelude(author: field::Address, reward: Amount) -> Ret<Self::Prelude> {
        Ok(Self::Prelude::new(
            author,
            reward,
            field::Fixed16::DEFAULT,
            field::Hash::DEFAULT,
        ))
    }
    #[cfg(feature = "execute")]
    fn bindings() -> Ret<Bindings> {
        Ok(Bindings {
            target: vmwire::catalog::HostInterface::mainnet(),
            expected: vmwire::catalog::MAINNET,
            policies: hvm::hosts::host_specs(),
            resolve: crate::ChainAction::host_fn,
            diagnostic: crate::ChainAction::diagnostic_host_fn,
        })
    }
}

#[cfg(feature = "mainnet")]
pub type DevConfig = Network<Fitsh>;
#[cfg(all(feature = "mainnet", feature = "execute"))]
pub type DevChain = Development<Fitsh>;

/// Development chain protocol. Optional fixture rows seed a fresh store.
#[derive(Clone)]
pub struct Network<S: DevSpec> {
    spec: std::marker::PhantomData<S>,
    pub address_policy: chain_policy::ChainPolicy,
    rows: GenesisRows,
}

impl<S: DevSpec> ProtocolTypes for Network<S> {
    type Action = S::Action;
    type Prelude = S::Prelude;
}
impl<S: DevSpec> Network<S> {
    pub fn new(address_policy: chain_policy::ChainPolicy) -> Ret<Self> {
        address_policy.vm()?;
        let mut rows = GenesisRows::new(address_policy.context());
        devcons::apply_genesis(
            &mut rows,
            &dev_producer(&address_policy),
            &Amount::mei(PRELUDE_AMOUNT),
        )?;
        Ok(Self {
            spec: std::marker::PhantomData,
            rows,
            address_policy,
        })
    }
    /// Stage initial fixture state. Failed fixture writes leave setup intact.
    pub fn preset<T>(&mut self, write: impl FnOnce(&mut dyn StateLayer) -> Ret<T>) -> Ret<T> {
        let mut rows = self.rows.clone();
        let result = write(&mut rows)?;
        self.rows = rows;
        Ok(result)
    }
}

pub struct DevHasher;

impl engine::BlockHasher for DevHasher {
    const HASH: base::BlockHashFn = dev_block_hash;
}

impl<S: DevSpec> EngineConfig for Network<S> {
    fn address_policy(&self) -> chain_policy::ChainPolicy {
        self.address_policy.clone()
    }
    type Hasher = DevHasher;

    fn params(&self) -> Ret<ParamTable> {
        let params = S::params()?;
        #[cfg(feature = "execute")]
        hvm::validate_params(&params)?;
        Ok(params)
    }

    fn chain_id(&self) -> u32 {
        S::CHAIN_ID
    }

    fn mint_params(&self) -> MintParams {
        S::mint_params()
    }

    fn flags_at(&self, height: u64) -> UpgradeFlags {
        S::flags_at(height)
    }

    fn protocol_rules_at(&self, height: u64) -> ProtocolRules {
        S::rules_at(height)
    }

    fn genesis(&self) -> Ret<BlockRefOf<S>> {
        devcons::dev_genesis_ref::<S>(
            dev_producer(&self.address_policy),
            Amount::mei(PRELUDE_AMOUNT),
            self.address_policy.context(),
        )
    }

    fn genesis_state_rows(&self) -> Ret<Vec<(Vec<u8>, Vec<u8>)>> {
        Ok(self.rows.clone().into_rows())
    }
}

#[cfg(feature = "execute")]
pub trait Executable:
    DevSpec<Action: base::ActionDispatch<TxExt = hvm::HvmTx>, Prelude: base::types::TxExec>
{
}
#[cfg(feature = "execute")]
impl<
        S: DevSpec<Action: base::ActionDispatch<TxExt = hvm::HvmTx>, Prelude: base::types::TxExec>,
    > Executable for S
{
}

#[cfg(feature = "execute")]
impl<S: Executable> engine::ExecutionConfig for Network<S> {
    type Shared = Arc<hvm::HvmConfig>;
    type TxExt = hvm::HvmTx;

    fn bind_execution(
        &self,
        params: &ParamTable,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<Self::Shared> {
        crate::execution::bind(
            params,
            S::LIMITS,
            &S::bindings()?,
            policy.clone(),
            crate::execution::Hosts::Chain,
        )
    }

    fn new_extension(shared: &Self::Shared) -> Self::TxExt {
        hvm::HvmTx::new(Arc::clone(shared))
    }

    fn begin_block(shared: &Self::Shared, layer: &mut dyn StateLayer, height: u64) -> Rerr {
        shared.begin_block(layer, height)
    }

    fn end_block(
        shared: &Self::Shared,
        layer: &mut dyn StateLayer,
        height: u64,
        fast: bool,
    ) -> Rerr {
        shared.end_block(layer, height, fast)
    }
}

#[cfg(feature = "execute")]
mod live {
    use super::*;
    use base::consensus::{BlockHistory, LongestHeightForkChoice};
    use base::types::{BlockBuilder, BlockHeader, BlockPkgView, BlockView};
    use chain::{BlockValidator, ChainConfig, NoAdmission, SubmitOutcome};
    use engine::storage::Storage;
    use field::Timestamp;

    use base::{TxOf, TxRefOf};
    use chain::Chain;
    use engine::Engine;

    pub struct Development<S>(std::marker::PhantomData<S>);

    impl<S: Executable> ChainConfig for Development<S> {
        type Engine = Network<S>;
        type Validator = DevRules;
        type Admission = NoAdmission;
        type Choice = LongestHeightForkChoice;
    }

    pub struct DevRules;

    impl<A, P> BlockValidator<A, P> for DevRules {
        fn validate_stateless(
            &self,
            _block: &base::types::BlockRef<A, P>,
            _mint: &MintParams,
        ) -> Rerr {
            Ok(())
        }

        fn validate_block_time(
            &self,
            block: &BlockHeader,
            parent: &BlockHeader,
            _now: u64,
        ) -> Rerr {
            if block.timestamp <= parent.timestamp {
                return Err(sys::errc(
                    sys::codes::LEDGER_RULE,
                    "block timestamp must strictly increase",
                ));
            }
            Ok(())
        }

        fn validate_against_parent(
            &self,
            _block: &base::types::BlockRef<A, P>,
            _parent: &dyn BlockPkgView,
            _history: &dyn BlockHistory,
            _now: u64,
            _flags: UpgradeFlags,
        ) -> Rerr {
            Ok(())
        }

        fn verify_after_state(
            &self,
            _block: &base::types::BlockRef<A, P>,
            _new_state: &dyn StateRead,
            _parent_state: &dyn StateRead,
        ) -> Rerr {
            Ok(())
        }
    }

    pub fn open_chain<S: Executable>(
        config: Network<S>,
        storage: Arc<dyn Storage>,
    ) -> Ret<Chain<Development<S>>> {
        let engine = Engine::open(config, storage)?;
        attach_chain(engine)
    }

    pub fn attach_chain<S: Executable>(
        engine: Arc<Engine<Network<S>>>,
    ) -> Ret<Chain<Development<S>>> {
        Chain::open(engine, DevRules, NoAdmission, LongestHeightForkChoice)
            .map(|chain| chain.with_confirmation_window(0))
    }

    /// Mine a candidate through the normal trial and block paths. A rejected
    /// transaction is omitted from the block and returned to the caller.
    pub fn mine_transaction<S: Executable>(
        chain: &mut Chain<Development<S>>,
        tx: TxRefOf<S>,
    ) -> Ret<(BlockRefOf<S>, Rerr)> {
        let reader = chain.reader();
        let now = reader
            .with_head_history(|_, header, _| next_time(header))?
            .result;
        let network_tx = reader.codec().bind_tx(tx.clone())?;
        reader.precheck_network_tx(&network_tx)?;
        match reader
            .with_head_trial(
                Some(dev_producer(&chain.codec().address_policy())),
                now,
                |trial| trial.try_tx(&network_tx),
            )?
            .result
        {
            engine::TrialOutcome::Rejected(error) => Ok((mine(chain, [])?, Err(error))),
            engine::TrialOutcome::Applied(_) => Ok((mine(chain, [tx])?, Ok(()))),
        }
    }

    fn next_time(parent: &BlockHeader) -> Ret<u64> {
        parent
            .timestamp
            .value()
            .checked_add(1)
            .ok_or_else(|| sys::err("dev timestamp overflow"))
    }

    pub fn mine<S: Executable>(
        chain: &mut Chain<Development<S>>,
        txs: impl IntoIterator<Item = TxRefOf<S>>,
    ) -> Ret<BlockRefOf<S>> {
        let parent = chain
            .reader()
            .block(None)?
            .ok_or_else(|| sys::err("missing dev chain head"))?;
        let mut header = BlockHeader::default();
        header.height = parent
            .header()
            .height
            .checked_add(1)
            .ok_or_else(|| sys::err("dev height overflow"))?;
        let now = next_time(parent.header())?;
        header.timestamp = Timestamp::from(now);
        header.prev_hash = parent.hash();
        header.difficulty = 1;
        let mut block = BlockBuilder::new(header);
        let prelude = S::prelude(
            dev_producer(&chain.codec().address_policy()),
            Amount::zero(),
        )?;
        block.push_transaction(TxRefOf::<S>::from_transaction(
            TxOf::<S>::Prelude(prelude),
            chain.codec().address_policy().context(),
        )?)?;
        for tx in txs {
            block.push_transaction(tx)?;
        }
        let block = chain.codec().seal_block(block.build())?;
        let SubmitOutcome::Connected(bind) = chain.submit_network_block(&block, now)? else {
            return Err(sys::err("produced dev block did not connect"));
        };
        if chain.stable()? != bind {
            return Err(sys::err("produced dev block did not become stable"));
        }
        Ok(block.block().clone())
    }
}

#[cfg(feature = "execute")]
pub use live::{attach_chain, mine, mine_transaction, open_chain, DevRules, Development};
