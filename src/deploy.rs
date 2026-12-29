//! `fitshc deploy` pricing. The compiler does not estimate storage fees.
//!
//! * `protocol_cost` is the action amount.
//! * `periods` selects a tier the node currently offers (`periods` or `p_max`).
//! * Neither asks the node for the price that can be included now.

pub use crate::contract_actions::build_update_payload;
use crate::contract_actions::{deploy_action, update_action};
use field::{Address, Amount};
use mainnet_tx::{TxSpec, UserAction, UserTransaction};
use vmwire::rt::{ContractEdit, ContractSto};

/// Export a mainnet user transaction without loading an execution backend.
fn unsigned(
    main: Address,
    fee: &Amount,
    gas: u8,
    timestamp: u64,
    action: UserAction,
    policy: &chain_policy::ChainPolicy,
) -> Result<UserTransaction, String> {
    TxSpec::new(
        base::types::TX_TYPE_3,
        main,
        fee.clone(),
        timestamp,
        gas,
        vec![action],
    )
    .into_transaction(policy.context())
    .map_err(|error| error.to_string())
}

#[allow(clippy::too_many_arguments)]
pub fn assemble_deploy_tx(
    main: Address,
    fee: &Amount,
    gas: u8,
    timestamp: u64,
    cost: Amount,
    nonce: u32,
    argv: Vec<u8>,
    sto: ContractSto,
    policy: &chain_policy::ChainPolicy,
) -> Result<UserTransaction, String> {
    let action = deploy_action(cost, nonce, argv, sto)?;
    unsigned(
        main,
        fee,
        gas,
        timestamp,
        UserAction::ContractDeploy(action),
        policy,
    )
}

pub fn assemble_update_tx(
    main: Address,
    fee: &Amount,
    gas: u8,
    timestamp: u64,
    cost: Amount,
    target: Address,
    edit: ContractEdit,
    policy: &chain_policy::ChainPolicy,
) -> Result<UserTransaction, String> {
    let action = update_action(cost, target, edit);
    unsigned(
        main,
        fee,
        gas,
        timestamp,
        UserAction::ContractUpdate(action),
        policy,
    )
}

/// The storage-fee quote returned by `GET /contract/storage_fee`.
#[derive(Debug, Clone)]
pub struct NodeQuote {
    pub periods: u64,
    pub p_max: u64,
    pub full_u232: u128,
    pub discount_u232: Option<u128>,
    pub next_periods_lo: u64,
    pub next_periods_hi: u64,
    /// Floor fee purity (u232 per billing byte) the quote was priced at.
    pub floor_purity: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PriceBasis {
    /// Current discount, or full price when the node has no discount tier.
    Quote,
    /// The configured `periods` matched a tier the node offered.
    Periods,
    /// Configured amount, with no quote.
    ProtocolCost,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedPrice {
    pub amount: Amount,
    pub basis: PriceBasis,
    /// Periods the amount was priced at. Absent for an explicit `protocol_cost`.
    pub periods: Option<u64>,
    /// `protocol_cost` was set together with `periods`; the periods were not used.
    pub ignored_periods: bool,
    /// Quote amount in u232 before the transaction's own fee purity is applied.
    pub u232: Option<u128>,
}

/// Choose the deploy amount.
///
/// `protocol_cost` wins. `periods` must equal the node's current discount
/// periods or `p_max`. The default uses the discount tier when the node
/// returns one, otherwise the full price.
pub fn select_price(
    quote: Option<&NodeQuote>,
    periods: Option<u64>,
    protocol_cost: Option<Amount>,
) -> Result<SelectedPrice, String> {
    if let Some(amount) = protocol_cost {
        return Ok(SelectedPrice {
            amount,
            basis: PriceBasis::ProtocolCost,
            periods: None,
            ignored_periods: periods.is_some(),
            u232: None,
        });
    }
    let quote = quote.ok_or_else(|| {
        "deploy needs [node] api to quote a storage fee, or [deploy] protocol_cost".to_string()
    })?;
    if let Some(want) = periods {
        if quote.discount_u232.is_some() && want == quote.periods {
            return Ok(SelectedPrice {
                amount: amount_u232(quote.discount_u232.unwrap()),
                basis: PriceBasis::Periods,
                periods: Some(want),
                ignored_periods: false,
                u232: quote.discount_u232,
            });
        }
        if want == quote.p_max {
            return Ok(SelectedPrice {
                amount: amount_u232(quote.full_u232),
                basis: PriceBasis::Periods,
                periods: Some(want),
                ignored_periods: false,
                u232: Some(quote.full_u232),
            });
        }
        let discount = if quote.discount_u232.is_some() {
            format!(" and the current discount periods {}", quote.periods)
        } else {
            String::new()
        };
        return Err(format!(
            "node does not offer periods {want} (full price is {} periods{}; \
             next block may move between {} and {})",
            quote.p_max, discount, quote.next_periods_lo, quote.next_periods_hi
        ));
    }
    if let Some(discount) = quote.discount_u232 {
        return Ok(SelectedPrice {
            amount: amount_u232(discount),
            basis: PriceBasis::Quote,
            periods: Some(quote.periods),
            ignored_periods: false,
            u232: Some(discount),
        });
    }
    Ok(SelectedPrice {
        amount: amount_u232(quote.full_u232),
        basis: PriceBasis::Quote,
        periods: Some(quote.p_max),
        ignored_periods: false,
        u232: Some(quote.full_u232),
    })
}

/// Raise a floor-priced quote to this transaction's fee purity.
/// At or below the floor the quote is unchanged.
pub fn scale_u232(quoted: u128, floor_purity: u64, tx_purity: u64) -> u128 {
    if floor_purity == 0 || tx_purity <= floor_purity {
        return quoted;
    }
    // Divide the whole part first. The remainder and purity both fit u64,
    // so the intermediate product fits even for large decimal quotes.
    let floor = u128::from(floor_purity);
    let purity = u128::from(tx_purity);
    let scaled = (quoted / floor)
        .saturating_mul(purity)
        .saturating_add((quoted % floor) * purity / floor);
    scaled
        .div_ceil(protocol::SETTLEMENT_SCALE)
        .saturating_mul(protocol::SETTLEMENT_SCALE)
}

pub fn amount_u232(v: u128) -> Amount {
    Amount::coin_u128(v, protocol::FEE_PRICING_UNIT)
}

/// Fixed-point round budget for the deploy price in `cmd_deploy`.
///
/// The price changes the transaction's billing size, the billing size
/// changes the type3 fee purity, and the purity rescales the price; one or
/// two rounds settle in practice (IA-DEPLOY-02). The budget bounds the
/// pathological chase without making it an error.
pub const PRICE_SETTLE_ROUNDS: u32 = 4;

/// Settle the deploy price against the transaction that carries it.
///
/// `purity_of` assembles the trial transaction for `cost` and returns its
/// type3 fee purity. Each round rescales `base_u232` by
/// `purity/floor_purity` (see [`scale_u232`]) until the price stops moving
/// or `rounds` is spent. Returns the settled price and, when the LAST round
/// still moved it, the `(price, u232 delta of that round)` pair — the
/// caller turns a pending move into a stderr warning rather than an error:
/// the settled value is still the best available price, and blocking the
/// deploy would help nobody.
pub fn settle_price(
    base_u232: u128,
    floor_purity: u64,
    rounds: u32,
    mut purity_of: impl FnMut(&Amount) -> Result<u64, String>,
) -> Result<(Amount, Option<u128>), String> {
    let mut cost_u232 = base_u232;
    let mut cost = amount_u232(base_u232);
    let mut unsettled: Option<u128> = None;
    for _ in 0..rounds {
        let purity = purity_of(&cost)?;
        let scaled = scale_u232(base_u232, floor_purity, purity);
        if scaled == cost_u232 {
            unsettled = None;
            break;
        }
        unsettled = Some(scaled.abs_diff(cost_u232));
        cost_u232 = scaled;
        cost = amount_u232(scaled);
    }
    Ok((cost, unsettled))
}

pub fn parse_quote(body: &str) -> Result<NodeQuote, String> {
    parse_operation_quote(body, None)
}

fn parse_operation_quote(body: &str, request: Option<(u64, &str)>) -> Result<NodeQuote, String> {
    let doc: serde_json::Value =
        serde_json::from_str(body).map_err(|e| format!("storage fee response is not JSON: {e}"))?;
    if doc.get("ret").and_then(|v| v.as_i64()) != Some(0) {
        return Err(format!("storage fee query failed: {body}"));
    }
    // Older nodes omit the new metadata. Never interpret an explicit
    // different pricing unit or a quote for another operation as this price.
    if doc.get("fee_purity_unit").is_some() && doc["fee_purity_unit"] != protocol::FEE_PRICING_UNIT
    {
        return Err("unexpected storage fee_purity_unit".into());
    }
    if let Some((raw, operation)) = request {
        if doc.get("raw_charge_bytes").is_some() {
            if json_u64(&doc, "raw_charge_bytes")? != raw {
                return Err("storage quote raw_charge_bytes mismatch".into());
            }
            let allowance = format!("{operation}_free_bytes");
            if doc.get(&allowance).is_some() {
                let free = json_u64(&doc, &allowance)?;
                if json_u64(&doc, "charge_bytes")? != raw.saturating_sub(free) {
                    return Err(format!(
                        "storage quote charge_bytes mismatch for {operation}"
                    ));
                }
            }
        }
    }
    let periods = json_u64(&doc, "periods")?;
    let p_max = json_u64(&doc, "p_max")?;
    let full_u232 = json_u128_string(&doc, "fee_full_u232")?;
    let discount_u232 = match doc.get("fee_discount_u232") {
        None | Some(serde_json::Value::Null) => None,
        Some(serde_json::Value::String(s)) => Some(parse_u128(s, "fee_discount_u232")?),
        Some(other) => {
            return Err(format!(
                "fee_discount_u232 has an unexpected shape: {other}"
            ));
        }
    };
    Ok(NodeQuote {
        periods,
        p_max,
        full_u232,
        discount_u232,
        next_periods_lo: json_u64(&doc, "next_periods_lo").unwrap_or(periods),
        next_periods_hi: json_u64(&doc, "next_periods_hi").unwrap_or(p_max),
        floor_purity: match doc.get("fee_purity_floor") {
            Some(serde_json::Value::String(s))
                if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) =>
            {
                s.parse().map_err(|_| "fee_purity_floor exceeds u64")?
            }
            _ => json_u64(&doc, "fee_purity_floor")?,
        },
    })
}

fn json_u64(doc: &serde_json::Value, key: &str) -> Result<u64, String> {
    // IA-DEPLOY-04: absent and wrong-typed used to share the `missing`
    // wording; name a type error as a type error.
    let value = doc
        .get(key)
        .ok_or_else(|| format!("storage fee response is missing {key}"))?;
    value
        .as_u64()
        .ok_or_else(|| format!("storage fee response field {key} is not an integer: {value}"))
}

fn json_u128_string(doc: &serde_json::Value, key: &str) -> Result<u128, String> {
    let value = doc
        .get(key)
        .ok_or_else(|| format!("storage fee response is missing {key}"))?;
    let raw = value
        .as_str()
        .ok_or_else(|| format!("storage fee response field {key} is not a string: {value}"))?;
    parse_u128(raw, key)
}

fn parse_u128(raw: &str, key: &str) -> Result<u128, String> {
    raw.parse::<u128>()
        .map_err(|_| format!("{key} is not an integer: {raw}"))
}

#[cfg(feature = "online-quote")]
mod online;
#[cfg(feature = "online-quote")]
pub use online::{fetch_quote, fetch_update_quote, http_get};
