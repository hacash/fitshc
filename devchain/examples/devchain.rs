//! Run a signed transfer on the configured development chain.
//!
//! `cargo run -p devchain --example devchain --features execute`

use devchain::configured::DevConfig;

fn dev_policy() -> chain_policy::ChainPolicy {
    hvm_address::VmPolicy::bind_versions(
        chain_policy::ChainPolicy::from_bits(0x380, chain_policy::Signer::ReservedLow32(7))
            .unwrap(),
        8,
        9,
    )
    .unwrap()
}

#[cfg(feature = "execute")]
fn main() -> sys::Rerr {
    let policy = dev_policy();
    use base::action::AddrOrPtr;
    use base::corestate::{hac_add, CoreStateRead};
    use base::types::{BlockView, TxBuilder, TX_TYPE_2};
    use devchain::configured::{mine, open_chain};
    use devchain::{ChainAction, DevPrelude};
    use engine::memstore::MemStorage;
    use field::Amount;
    use sys::ToHex;

    let alice_account = sys::Account::create_by_secret_key_value([1u8; 32])?;
    let bob_account = sys::Account::create_by_secret_key_value([2u8; 32])?;
    let alice = policy.account_address(*alice_account.address());
    let bob = policy.account_address(*bob_account.address());

    let mut config = DevConfig::new(policy.clone())?;
    config.preset(|rows| hac_add(rows, &alice, &Amount::mei(1_000)))?;
    let mut chain = open_chain(config, MemStorage::new())?;

    let mut builder =
        TxBuilder::<ChainAction, DevPrelude>::standard(TX_TYPE_2, alice, Amount::mei(20))?;
    builder.push_action(ChainAction::TransferHacTo(
        protocol::transfer::TransferHacTo::new(AddrOrPtr::Addr(bob), Amount::mei(500)),
    ))?;
    builder.fill_sign_account(&alice_account, &policy)?;
    builder.fill_sign_account(&bob_account, &policy)?;
    let block = mine(&mut chain, [builder.finalize(policy.context())?])?;

    let balances = chain
        .reader()
        .with_head_state(|_, state| {
            let view = CoreStateRead::wrap(state);
            Ok((view.balance_hac(&alice)?, view.balance_hac(&bob)?))
        })?
        .result;
    println!(
        "devchain block {} at height {}",
        block.hash().as_ref().to_hex(),
        block.header().height
    );
    println!(
        "alice {} balance: {}",
        alice.as_ref().to_hex(),
        balances.0.to_fin_string()
    );
    println!(
        "bob   {} balance: {}",
        bob.as_ref().to_hex(),
        balances.1.to_fin_string()
    );
    Ok(())
}

#[cfg(not(feature = "execute"))]
fn main() -> sys::Rerr {
    use engine::memstore::MemStorage;

    let storage = MemStorage::new();
    engine::genesis::init_genesis(&DevConfig::new(dev_policy())?, storage.as_ref())?;
    println!(
        "devchain booted wire-only at height {} (magic {:#010x})",
        storage.checkpoint().height(),
        devchain::DEV_MAGIC
    );
    println!("Run with --features execute to execute transactions.");
    Ok(())
}
