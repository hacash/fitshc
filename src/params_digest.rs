//! Test locks pin the same mainnet sections used by the development chain.
use hacash_params::*;
use mainnet_exec_params::execution_params;

/// ParamTable encodes each section with its name and length in sorted order.
/// Also pin VM limits and activation heights defined outside the table.
pub fn params_digest(policy: &chain_policy::ChainPolicy) -> String {
    profile_digest(MAINNET_CHAIN_ID, mint_params(), policy)
}

fn profile_digest(
    chain_id: u32,
    mint: base::consensus::MintParams,
    policy: &chain_policy::ChainPolicy,
) -> String {
    let mut bytes = execution_params().encode_all();
    bytes.extend_from_slice(b"fitsh-address-policy-v1");
    bytes.extend_from_slice(&policy.bits().to_be_bytes());
    bytes.extend_from_slice(policy.identity());
    bytes.extend_from_slice(&[COMPUTE_LIMIT_BYTE, RESOURCE_LIMIT_BYTE, STORAGE_LIMIT_BYTE]);
    for height in [
        HAC_SELF_TRANSFER_BALANCE_CHECK_FROM,
        FITSH_OPCODES_DISABLED_WINDOW[0],
        FITSH_OPCODES_DISABLED_WINDOW[1],
        MAINNET_HACD_CUSTOM_MESSAGE_AFTER as u64,
        MAINNET_HACD_BURN_90_PERCENT_AFTER as u64,
    ] {
        bytes.extend_from_slice(&height.to_be_bytes());
    }

    bytes.extend_from_slice(&chain_id.to_be_bytes());
    for limit in mint_limits(mint) {
        bytes.extend_from_slice(&limit.to_be_bytes());
    }
    hex::encode(sys::calculate_hash(bytes))[..16].to_string()
}

fn mint_limits(mint: base::consensus::MintParams) -> [u64; 6] {
    [
        mint.max_block_txs as u64,
        mint.max_block_size as u64,
        mint.max_tx_size as u64,
        mint.each_block_target_time,
        mint.difficulty_adjust_blocks,
        mint.difficulty_group_blocks,
    ]
}
