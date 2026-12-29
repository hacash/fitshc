//! Deployment vocabulary shared by the test frontend, the call/gas prelude
//! and the run backend: the default fee/gas/timestamp constants and the
//! protocol-cost estimators. (the old call-track plan shapes —
//! `DeployPlan` / `DeployTarget` / `PreparedRun` — are gone; ONE planner
//! lives in `testrt_front::PreludeCtx` now. The constants and the
//! estimators keep their corpus-facing signatures.)

use field::{Address, Amount};

/// Fee for assembled transactions (per gas unit pricing base). 1:240 = 1 zhu.
pub const DEFAULT_FEE_TEXT: &str = "1:240";
/// `--gas-max` default byte.
pub const DEFAULT_GAS_MAX: u8 = 17;
/// Timestamps advance one per transaction from this base (fixed input →
/// fixed hashes).
pub const DEFAULT_BASE_TIMESTAMP: u64 = 1735689600; // 2025-01-01T00:00:00Z

/// The shared full-price fixed-point loop behind both estimators: price
/// `charge_bytes` of billable storage at the `period_floor` deposit plus 3%
/// headroom, iterating `protocol_cost` until `settlement_amount` settles.
/// `mk_action` builds the priced action for the current protocol-cost
/// candidate (fee purity depends on the fee amount's unit, so the pricing
/// transaction is built inline, exactly like the CLI estimator).
fn estimate_full_price(
    charge_bytes: u128,
    fee: &Amount,
    mut mk_action: impl FnMut(Amount) -> devchain::ChainAction,
    policy: &chain_policy::ChainPolicy,
) -> Amount {
    const SAFETY_NUM: u128 = 103;
    const SAFETY_DEN: u128 = 100;
    const MAX_ITERS: usize = 6;
    if charge_bytes == 0 {
        return Amount::zero();
    }
    // Pin (pinned semantics): simulated deploys/updates pay the minimum
    // lawful deposit — the `period_floor` (10) storage periods — plus the
    // same 3% headroom the CLI estimator uses. Full-price (10000-period)
    // deposits would ask tens of thousands of HAC for small test contracts;
    // tests that care about rent semantics use `advance` and the recover
    // branch instead.
    let periods = mainnet_exec_params::contract_storage_fee_params().period_floor as u128;
    let acc = accounts::Account::create_by_password("123456").unwrap();
    let addr = policy.account_address(*acc.address());
    let mut cur = Amount::unit232(1);
    let mut best_need: u128 = 0;
    for _ in 0..MAX_ITERS {
        let mut pricing_tx =
            base::types::TxBuilder::<devchain::ChainAction, devchain::DevPrelude>::standard_by(
                base::types::TX_TYPE_3,
                addr,
                fee.clone(),
                0,
            )
            .expect("type 3 pricing transaction");
        pricing_tx.push_action(mk_action(cur.clone())).unwrap();
        pricing_tx.set_gas_max(8).unwrap();
        pricing_tx.fill_sign_account(&acc, policy).unwrap();
        let fee_purity = base::types::TxProtocol::fee_purity(&pricing_tx.build(), policy)
            .max(hacash_params::INITIAL_FEE_PURITY_FLOOR) as u128;
        let mut need = fee_purity
            .saturating_mul(charge_bytes)
            .saturating_mul(periods);
        need = need
            .saturating_mul(SAFETY_NUM)
            .saturating_add(SAFETY_DEN - 1)
            / SAFETY_DEN;
        if need > best_need {
            best_need = need;
        }
        let next = Amount::coin_u128(
            best_need.max(1).div_ceil(protocol::SETTLEMENT_SCALE),
            protocol::GAS_SETTLEMENT_UNIT,
        );
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

/// Protocol-cost estimate for a simulated deploy — the same full-price
/// iterative estimator the `build` command uses, so test deploys pay what
/// real ones would (the chain checks sufficiency, not the exact figure).
pub fn estimate_deploy_cost(
    sto: &crate::vm::contract::ContractSto,
    fee: &Amount,
    nonce: u32,
    argv: &[u8],
    policy: &chain_policy::ChainPolicy,
) -> Amount {
    let charge_bytes = crate::vm::action::contract_deploy_charge_bytes(sto) as u128;
    estimate_full_price(
        charge_bytes,
        fee,
        |cur| {
            devchain::ChainAction::ContractDeploy(crate::vm::action::ContractDeploy {
                protocol_cost: cur,
                nonce: field::Uint4::from(nonce),
                construct_argv: field::BytesW2::from(argv.to_vec()).unwrap_or_default(),
                contract: sto.clone(),
                marks: Default::default(),
            })
        },
        policy,
    )
}

/// Protocol-cost estimate for a simulated contract update.
///
/// Same iterative full-price estimator as [`estimate_deploy_cost`] — the chain
/// checks sufficiency, not the exact figure — but the billable bytes are the
/// **edit payload** (`ContractEdit::size()`), which is exactly what
/// `contract_update_execute` charges (`enforce_contract_storage_fee(ctx,
/// edit.size(), ..)`). The action carries the target address so the pricing
/// transaction is wire-identical to the real update tx for purity purposes.
pub fn estimate_update_cost(
    edit: &crate::vm::contract::ContractEdit,
    address: Address,
    fee: &Amount,
    policy: &chain_policy::ChainPolicy,
) -> Amount {
    let charge_bytes = field::Encode::size(edit) as u128;
    estimate_full_price(
        charge_bytes,
        fee,
        |cur| {
            devchain::ChainAction::ContractUpdate(crate::vm::action::ContractUpdate {
                protocol_cost: cur,
                address,
                edit: edit.clone(),
                marks: Default::default(),
            })
        },
        policy,
    )
}
