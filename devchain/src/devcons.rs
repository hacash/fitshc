//! Wire, genesis and parameter helpers shared by development chain hosts.

use base::consensus::MintParams;
use base::params::ParamTable;
use base::state::StateLayer;
use base::types::{BlockBuilder, BlockHeader};
use field::{Address, Amount};
#[cfg(feature = "execute")]
use hvm::contract_vm::{ContractStorageFeeParams, VmFeePurityParams};
#[cfg(feature = "mainnet")]
use protocol::mainnet::params::InscriptionRules;
use protocol::params::ProtocolParams;
use sys::Rerr;

use crate::{configured::DevSpec, dev_block_hash};
use base::{BlockRefOf, TxOf, TxRefOf};

/// Encoded compute, resource and storage limits for local HVM execution.
pub const DEV_GAS_LIMITS: [u8; 3] = [72, 56, 99];

/// Build the dev genesis block: `BlockBuilder`-built, height 0, one
/// `DefaultPreludeTx` crediting `producer` with `amount`.
pub(crate) fn dev_genesis_ref<S: DevSpec>(
    producer: Address,
    amount: Amount,
    ctx: chain_policy::DecodeContext,
) -> sys::Ret<BlockRefOf<S>> {
    let header = BlockHeader {
        height: 0,
        difficulty: 1,
        ..Default::default()
    };
    let prelude = S::prelude(producer, amount)?;
    let mut builder = BlockBuilder::new(header);
    builder
        .push_transaction(TxRefOf::<S>::from_transaction(
            TxOf::<S>::Prelude(prelude),
            ctx,
        )?)
        .expect("genesis prelude fits the wire tx count");
    builder.update_mrklroot();
    BlockRefOf::<S>::from_block(builder.build(), dev_block_hash, ctx)
}

/// Limits for development blocks and transactions.
pub fn mint_params() -> MintParams {
    MintParams {
        max_block_txs: 1024,
        max_block_size: 1_048_576,
        max_tx_size: 65_536,
        each_block_target_time: 1,
        difficulty_adjust_blocks: 0,
        difficulty_group_blocks: 0,
    }
}

pub fn apply_genesis(layer: &mut dyn StateLayer, producer: &Address, reward: &Amount) -> Rerr {
    base::corestate::hac_add(layer, producer, reward)?;
    Ok(())
}

/// Local activation windows and fees stay stable independently of other chains.
/// Use the protocol defaults for action limits and the gas lookup table.
pub fn param_table() -> ParamTable {
    let mut table = ParamTable::new();
    let protocol = ProtocolParams {
        max_tx_size: mint_params().max_tx_size as u64,
        // The development chain has no fee cap.
        max_fee: u64::MAX,
        // Type-1 transactions follow the development chain's activation height.
        type1_deprecated_after_height: 33_033,
        fee_size_limit_after_height: 200_000,
        max_fee_size_after_limit_height: 6,
        tex_repeat_disabled_from_height: 800_000,
        tex_repeat_disabled_until_height: 802_500,
        initial_fee_purity_floor: 50_000_000_000,
        fee_purity_reductions: Vec::new(),
        tx_gas_budget_cap_byte: 99,
        ..ProtocolParams::default()
    };
    #[cfg(feature = "execute")]
    table
        .put(VmFeePurityParams {
            initial_floor: protocol.initial_fee_purity_floor,
            reductions: protocol.fee_purity_reductions.clone(),
        })
        .expect("fresh table takes vm_fee_purity");
    table
        .put(protocol)
        .expect("fresh table takes protocol.params");
    table
        .put(protocol::params::RewardTable {
            steps: vec![(0, 100)],
        })
        .expect("fresh table takes mint.reward");
    // The FitSH preset alone needs the inscription host.
    #[cfg(feature = "mainnet")]
    table
        .put(InscriptionRules {
            cooldown_blocks: 200,
            content_max_bytes: protocol::mainnet::consts::INSCRIPTION_CONTENT_MAX_BYTES,
            readable_type_max: protocol::mainnet::consts::INSCRIPTION_READABLE_TYPE_MAX,
            max_per_diamond: protocol::mainnet::consts::INSCRIPTION_MAX_PER_DIAMOND,
            append_free_max: 10,
            append_tier1_max: 40,
            append_tier2_max: 100,
        })
        .expect("fresh table takes inscription rules");
    // Development leaves the storage discount schedule disabled.
    #[cfg(feature = "execute")]
    table
        .put(ContractStorageFeeParams::disabled())
        .expect("fresh table takes contract_storage_fee");
    table
}
