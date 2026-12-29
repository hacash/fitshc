#![forbid(unsafe_code)]

//! Development protocol, persistent chain and in-memory simulation for local execution.

use hvm_address::VmPolicyExt as _;
#[cfg(feature = "mainnet")]
pub mod actions;
pub mod configured;
pub mod devcons;
#[cfg(feature = "execute")]
mod execution;
#[cfg(feature = "execute")]
pub mod sim;

#[cfg(feature = "mainnet")]
pub use actions::ChainAction;
pub use base::registry::sys_block_hasher as dev_block_hash;
pub use protocol::prelude::DefaultPreludeTx as DevPrelude;

pub use devcons::param_table;
use field::Address;

#[cfg(feature = "mainnet")]
base::chain_types! {
    config: configured::Fitsh,
    action: ChainAction,
    prelude: DevPrelude,

    chain: configured::DevChain,
}

#[cfg(all(feature = "mainnet", feature = "execute"))]
pub type Engine = engine::Engine<configured::DevConfig>;
/// Development chain ID.
pub const DEV_CHAIN_ID: u32 = 0x0000_de00;

/// Dev network magic.
pub const DEV_MAGIC: u32 = 0xDE00_7A6E;

/// Fixed genesis reward address.
const PRODUCER_BYTES: [u8; 21] = [
    0, b'd', b'e', b'v', b'-', b'p', b'r', b'o', b'd', b'u', b'c', b'e', b'r', b'-', b'0', b'0',
    b'0', b'0', b'0', b'1', 0,
];

/// Genesis funding of the dev producer (meri/HAC unit, stored as
/// `Amount::mei`).
pub const PRELUDE_AMOUNT: u64 = 1_000_000;

/// The dev producer address.
pub fn dev_producer(policy: &chain_policy::ChainPolicy) -> Address {
    policy.account_address(PRODUCER_BYTES)
}

fn padded_payload(suffix: &[u8]) -> [u8; 20] {
    assert!(suffix.len() <= 20, "address suffix too long");
    let mut out = [0; 20];
    out[..suffix.len()].copy_from_slice(suffix);
    out
}

/// Signer address using the dev chain's configured derivation.
pub fn privkey_addr(suffix: &[u8], policy: &chain_policy::ChainPolicy) -> Address {
    let mut raw = [0; Address::SIZE];
    raw[1..].copy_from_slice(&padded_payload(suffix));
    policy.account_address(raw)
}

/// Contract address using the dev chain's VM policy.
pub fn contract_addr(suffix: &[u8], policy: &chain_policy::ChainPolicy) -> sys::Ret<Address> {
    policy.derive_contract(padded_payload(suffix))
}
