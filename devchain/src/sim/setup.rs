//! Position-aware state.json parsing and fixture installation.
use base::corestate::CoreState;
use base::state::StateLayer;
use field::{Address, Amount};
use hvm::rt::Value;
use std::collections::HashMap;
use sys::{Rerr, Ret};

macro_rules! fail {
    ($($args:tt)*) => { Err(sys::errf!($($args)*)) };
}

/// Parsed state.json preamble.
#[derive(Clone, Debug, Default)]
pub struct SimStateSetup {
    pub height: u64,
    pub author: Address,
    pub balances: Vec<(Address, SimBalanceSetup)>,
    /// `asset_metas` registrations, applied before balances (production
    /// AssetCreate order: metadata precedes the issuer balance grant).
    pub asset_metas: Vec<field::AssetSmelt>,
    pub storage: Vec<(Address, Vec<(Value, Value)>)>,
}

/// One balance entry. Omitted fields default to zero.
#[derive(Clone, Debug, Default)]
pub struct SimBalanceSetup {
    pub hac: Option<Amount>,
    pub sat: Option<u64>,
    pub diamonds: Vec<String>,
    pub assets: Vec<(u64, u64)>,
}

/// Resolve a state.json key: registered name first, then readable address.
/// Pinned: names win over addresses. The name table the CLI builds carries
/// both accounts and this run's deployed contract names (deploy addresses
/// are precomputed deterministically at plan time), so `balances` keys and
/// `asset_metas` issuers can name not-yet-deployed contracts.
fn resolve_state_key(
    key: &str,
    names: &HashMap<String, Address>,
    what: &str,
    ctx: chain_policy::DecodeContext,
) -> Ret<Address> {
    if let Some(addr) = names.get(key) {
        field::Decode::validate(addr, ctx)?;
        return Ok(*addr);
    }
    Address::from_readable(key, ctx).map_err(|_| {
        sys::Error::fault(format!(
            "state.json {} '{}' is neither a registered name nor a readable address",
            what, key
        ))
    })
}

/// Parse a state.json document (strict: unknown fields are errors; every
/// error carries the offending line, `line N: ...`).
pub fn parse_state_json(
    json: &str,
    names: &HashMap<String, Address>,
    ctx: chain_policy::DecodeContext,
) -> Ret<SimStateSetup> {
    let root =
        super::posjson::parse(json).map_err(|e| sys::Error::fault(format!("parse failed: {e}")))?;
    let root_obj = root
        .as_obj()
        .ok_or_else(|| sys::Error::fault(format!("line {}: root must be an object", root.line)))?;

    let mut setup = SimStateSetup {
        height: 0,
        author: ctx.address_policy.account_address([0; Address::SIZE]),
        balances: Vec::new(),
        asset_metas: Vec::new(),
        storage: Vec::new(),
    };
    for entry in root_obj {
        let field = entry.key.as_str();
        let value = &entry.val;
        let ferr = |msg: String| sys::Error::fault(format!("line {}: {}", entry.key_line, msg));
        match field {
            "height" => {
                setup.height = value
                    .as_u64()
                    .ok_or_else(|| ferr("height must be a non-negative integer".to_string()))?;
            }
            "author" => {
                // Resolve the author through `addr` first, then try a readable address.
                let text = value.as_str().ok_or_else(|| {
                    ferr("author must be a name from addr or a readable address string".to_string())
                })?;
                setup.author = resolve_state_key(text, names, "author", ctx)
                    .map_err(|e| ferr(format!("{e}")))?;
            }
            "balances" => {
                let obj = value
                    .as_obj()
                    .ok_or_else(|| ferr("balances must be an object".to_string()))?;
                for who in obj {
                    let addr = resolve_state_key(&who.key, names, "balances key", ctx)
                        .map_err(|e| sys::Error::fault(format!("line {}: {e}", who.key_line)))?;
                    setup.balances.push((addr, parse_balance_entry(who)?));
                }
            }
            "asset_metas" => {
                let obj = value
                    .as_obj()
                    .ok_or_else(|| ferr("asset_metas must be an object".to_string()))?;
                for meta in obj {
                    setup
                        .asset_metas
                        .push(parse_asset_meta_entry(meta, names, ctx)?);
                }
            }
            "storage" => {
                let obj = value
                    .as_obj()
                    .ok_or_else(|| ferr("storage must be an object".to_string()))?;
                for contract in obj {
                    let addr = resolve_state_key(&contract.key, names, "storage key", ctx)
                        .map_err(|e| {
                            sys::Error::fault(format!("line {}: {e}", contract.key_line))
                        })?;
                    let list = contract.val.as_arr().ok_or_else(|| {
                        sys::Error::fault(format!(
                            "line {}: storage.{} entries must be an array",
                            contract.val.line, contract.key
                        ))
                    })?;
                    let mut parsed = Vec::with_capacity(list.len());
                    for item in list {
                        let item_obj = item.as_obj().ok_or_else(|| {
                            sys::Error::fault(format!(
                                "line {}: storage.{} entry must be an object",
                                item.line, contract.key
                            ))
                        })?;
                        let mut key_value = None;
                        let mut value_value = None;
                        for kv in item_obj {
                            match kv.key.as_str() {
                                "key" => {
                                    key_value = Some(parse_fitsh_literal(
                                        kv.val.as_str().ok_or_else(|| {
                                            sys::Error::fault(format!(
                                                "line {}: storage key must be a string",
                                                kv.val.line
                                            ))
                                        })?,
                                        ctx.address_policy,
                                    )?)
                                }
                                "value" => {
                                    value_value = Some(parse_fitsh_literal(
                                        kv.val.as_str().ok_or_else(|| {
                                            sys::Error::fault(format!(
                                                "line {}: storage value must be a string",
                                                kv.val.line
                                            ))
                                        })?,
                                        ctx.address_policy,
                                    )?)
                                }
                                other => {
                                    return fail!(
                                        "line {}: storage entry unknown field '{}'",
                                        kv.key_line,
                                        other
                                    );
                                }
                            }
                        }
                        let key_value = key_value.ok_or_else(|| {
                            sys::Error::fault(format!(
                                "line {}: storage entry missing 'key'",
                                item.line
                            ))
                        })?;
                        let value_value = value_value.ok_or_else(|| {
                            sys::Error::fault(format!(
                                "line {}: storage entry missing 'value'",
                                item.line
                            ))
                        })?;
                        parsed.push((key_value, value_value));
                    }
                    setup.storage.push((addr, parsed));
                }
            }
            // The CLI supplies the resolved name map before chain setup.
            "addr" => {}
            // Constant overrides apply during compilation.
            "const" => {}
            other => {
                if other == "names" {
                    return fail!(
                        "line {}: unknown top-level field 'names' — the world layer was \
                         UNIFIED into 'addr'; rename the field",
                        entry.key_line
                    );
                }
                return fail!(
                    "line {}: unknown top-level field '{}' \
                     (supported: height / author / balances / asset_metas / storage / addr / const)",
                    entry.key_line,
                    other
                );
            }
        }
    }
    Ok(setup)
}

fn parse_balance_entry(who: &super::posjson::Entry) -> Ret<SimBalanceSetup> {
    let obj = who.val.as_obj().ok_or_else(|| {
        sys::Error::fault(format!(
            "line {}: balances.'{}' must be an object",
            who.val.line, who.key
        ))
    })?;
    let mut setup = SimBalanceSetup::default();
    for field in obj {
        let value = &field.val;
        let ferr = |msg: String| sys::Error::fault(format!("line {}: {}", field.key_line, msg));
        match field.key.as_str() {
            "hac" => {
                let text = value.as_str().ok_or_else(|| {
                    ferr(format!(
                        "balances.'{}'.hac must be an amount string",
                        who.key
                    ))
                })?;
                setup.hac = Some(
                    Amount::from(text).map_err(|e| ferr(format!("hac '{text}' invalid: {e}")))?,
                );
            }
            "sat" => {
                setup.sat = Some(value.as_u64().ok_or_else(|| {
                    ferr(format!(
                        "balances.'{}'.sat must be a non-negative integer",
                        who.key
                    ))
                })?);
            }
            "diamonds" => {
                let list = value.as_arr().ok_or_else(|| {
                    ferr(format!("balances.'{}'.diamonds must be an array", who.key))
                })?;
                for name in list {
                    setup.diamonds.push(
                        name.as_str()
                            .ok_or_else(|| {
                                sys::Error::fault(format!(
                                    "line {}: diamond names must be strings",
                                    name.line
                                ))
                            })?
                            .to_string(),
                    );
                }
            }
            "assets" => {
                let list = value.as_arr().ok_or_else(|| {
                    ferr(format!("balances.'{}'.assets must be an array", who.key))
                })?;
                for asset in list {
                    let asset_obj = asset.as_obj().ok_or_else(|| {
                        sys::Error::fault(format!(
                            "line {}: balances.'{}'.assets entries must be objects",
                            asset.line, who.key
                        ))
                    })?;
                    let mut serial = None;
                    let mut amount = None;
                    for kv in asset_obj {
                        match kv.key.as_str() {
                            "serial" => {
                                serial = Some(kv.val.as_u64().ok_or_else(|| {
                                    sys::Error::fault(format!(
                                        "line {}: asset serial must be a non-negative integer",
                                        kv.val.line
                                    ))
                                })?)
                            }
                            "amount" => {
                                amount = Some(kv.val.as_u64().ok_or_else(|| {
                                    sys::Error::fault(format!(
                                        "line {}: asset amount must be a non-negative integer",
                                        kv.val.line
                                    ))
                                })?)
                            }
                            other => {
                                return fail!(
                                    "line {}: unknown field '{}' in balances.'{}'.assets",
                                    kv.key_line,
                                    other,
                                    who.key
                                );
                            }
                        }
                    }
                    let serial = serial.ok_or_else(|| {
                        sys::Error::fault(format!(
                            "line {}: balances.'{}'.assets entry missing integer serial",
                            asset.line, who.key
                        ))
                    })?;
                    let amount = amount.ok_or_else(|| {
                        sys::Error::fault(format!(
                            "line {}: balances.'{}'.assets entry missing amount",
                            asset.line, who.key
                        ))
                    })?;
                    setup.assets.push((serial, amount));
                }
            }
            other => {
                return fail!(
                    "line {}: unknown field '{}' in balances.'{}' \
                     (supported: hac / sat / diamonds / assets)",
                    field.key_line,
                    other,
                    who.key
                );
            }
        }
    }
    Ok(setup)
}

/// Parse one `asset_metas` entry (`"<serial>": { issuer, cap, decimals,
/// ticket?, name? }`). Validation mirrors the production AssetCreate
/// invariants that are height- and policy-independent; the mainnet
/// min-serial / issuance pacing and the protocol fee are deliberately NOT
/// enforced (test genesis registers arbitrary serials, e.g. LP tokens).
fn parse_asset_meta_entry(
    meta: &super::posjson::Entry,
    names: &HashMap<String, Address>,
    ctx: chain_policy::DecodeContext,
) -> Ret<field::AssetSmelt> {
    let serial_text = &meta.key;
    let err = |line: usize, msg: String| {
        sys::Error::fault(format!("line {line}: asset_metas.{serial_text}: {msg}"))
    };
    // Canonical decimal serial key (no leading zeros unless "0").
    let serial = if !serial_text.is_empty()
        && serial_text.bytes().all(|b| b.is_ascii_digit())
        && (serial_text.len() == 1 || !serial_text.starts_with('0'))
    {
        serial_text
            .parse::<u64>()
            .map_err(|_| err(meta.key_line, "serial does not fit u64".to_string()))?
    } else {
        return Err(err(
            meta.key_line,
            format!("key '{serial_text}' is not a canonical decimal serial"),
        ));
    };
    let obj = meta.val.as_obj().ok_or_else(|| {
        err(
            meta.val.line,
            format!("entry for serial {serial} must be an object"),
        )
    })?;
    let mut issuer_text: Option<&str> = None;
    let mut cap: Option<u64> = None;
    let mut decimals: Option<u8> = None;
    let mut ticket: Option<String> = None;
    let mut name: Option<String> = None;
    for kv in obj {
        let kerr = |msg: String| err(kv.key_line, msg);
        match kv.key.as_str() {
            "issuer" => {
                issuer_text = Some(kv.val.as_str().ok_or_else(|| {
                    kerr(
                        "issuer must be a string (account or contract name, or readable address)"
                            .to_string(),
                    )
                })?);
            }
            "cap" => {
                let text = match &kv.val.value {
                    super::posjson::PValue::Str(s) => s.clone(),
                    _ => kv.val.as_u64().map(|n| n.to_string()).ok_or_else(|| {
                        kerr("cap must be a non-negative integer or decimal string".to_string())
                    })?,
                };
                cap = Some(
                    text.parse::<u64>()
                        .map_err(|_| kerr(format!("cap '{text}' is not a valid u64 integer")))?,
                );
            }
            "decimals" => {
                let d = kv
                    .val
                    .as_u64()
                    .ok_or_else(|| kerr("decimals must be a non-negative integer".to_string()))?;
                if d > 16 {
                    return Err(kerr("decimals cannot exceed 16".to_string()));
                }
                decimals = Some(d as u8);
            }
            "ticket" => {
                ticket = Some(
                    kv.val
                        .as_str()
                        .ok_or_else(|| kerr("ticket must be a string".to_string()))?
                        .to_string(),
                );
            }
            "name" => {
                name = Some(
                    kv.val
                        .as_str()
                        .ok_or_else(|| kerr("name must be a string".to_string()))?
                        .to_string(),
                );
            }
            other => {
                return Err(kerr(format!(
                    "unknown field '{other}' (supported: issuer / cap / decimals / ticket / name)"
                )));
            }
        }
    }
    let issuer_text =
        issuer_text.ok_or_else(|| err(meta.val.line, "missing 'issuer'".to_string()))?;
    let issuer = resolve_state_key(issuer_text, names, "asset_metas issuer", ctx)
        .map_err(|e| err(kv_line_of(obj, "issuer"), format!("{e}")))?;
    let cap = cap.ok_or_else(|| err(meta.val.line, "missing 'cap'".to_string()))?;
    let decimals = decimals.ok_or_else(|| err(meta.val.line, "missing 'decimals'".to_string()))?;
    // Production AssetCreate invariants.
    if serial == 0 {
        return Err(err(meta.key_line, "serial cannot be zero".to_string()));
    }
    if cap == 0 {
        return Err(err(
            kv_line_of(obj, "cap"),
            "supply must be greater than zero".to_string(),
        ));
    }
    if !issuer.is_supported_by(ctx.address_policy.admission()) {
        return Err(err(
            kv_line_of(obj, "issuer"),
            format!(
                "issuer address version {} is not supported",
                issuer.version()
            ),
        ));
    }
    if ctx.address_policy.is_unknown(&issuer) {
        return Err(err(
            kv_line_of(obj, "issuer"),
            format!(
                "issuer cannot be a system address with unknown private key ({})",
                issuer.to_readable()
            ),
        ));
    }
    let ticket = ticket.unwrap_or_else(|| "TEST".to_string());
    if ticket.is_empty() || ticket.len() > 10 {
        return Err(err(
            kv_line_of(obj, "ticket"),
            "ticket length must be 1 ~ 10".to_string(),
        ));
    }
    if !sys::check_readable_string(ticket.as_bytes()) {
        return Err(err(
            kv_line_of(obj, "ticket"),
            "ticket must be ascii2 readable string".to_string(),
        ));
    }
    let name = name.unwrap_or_else(|| format!("asset {serial}"));
    if name.is_empty() || name.len() > 32 {
        return Err(err(
            kv_line_of(obj, "name"),
            "name length must be 1 ~ 32".to_string(),
        ));
    }
    if !sys::check_readable_string(name.as_bytes()) {
        return Err(err(
            kv_line_of(obj, "name"),
            "name must be ascii2 readable string".to_string(),
        ));
    }
    Ok(field::AssetSmelt {
        serial: field::Fold64::from(serial)?,
        supply: field::Fold64::from(cap)?,
        decimal: field::Uint1::from(decimals),
        issuer,
        ticket: field::BytesW1::from(ticket.into_bytes())?,
        name: field::BytesW1::from(name.into_bytes())?,
    })
}

/// Line of the entry with this key (value line), for pinpointing which
/// sub-field a production-mirror violation came from.
fn kv_line_of(obj: &[super::posjson::Entry], key: &str) -> usize {
    super::posjson::Entry::find(obj, key)
        .map(|e| e.val.line)
        .unwrap_or(0)
}

/// Write one state.json asset_metas entry: the production AssetCreate
/// metadata transition (`CoreState::asset_set`) — same disk key
/// (`0x11 || fold64(serial)`) and wire encoding, no fee, no mint totals.
pub(super) fn write_setup_asset_meta(
    layer: &mut dyn StateLayer,
    smelt: &field::AssetSmelt,
) -> Rerr {
    let mut state = CoreState::wrap(layer);
    if state.asset(&smelt.serial)?.is_some() {
        return fail!("Asset serial {} already exists", smelt.serial.uint());
    }
    state.asset_set(&smelt.serial, smelt);
    Ok(())
}

/// Write one state.json balance entry: the whole Balance is built from the
/// given subfields (omitted ones are zero), plus diamond records
/// and the owned list when `diamonds` is present.
pub(super) fn write_setup_balance(
    layer: &mut dyn StateLayer,
    addr: &Address,
    setup: &SimBalanceSetup,
) -> Rerr {
    let mut state = CoreState::wrap(layer);
    let mut balance = field::Balance {
        hacash: setup.hac.clone().unwrap_or_default(),
        ..Default::default()
    };
    if let Some(sat) = setup.sat {
        balance.satoshi = field::SatoshiAuto::from_satoshi(&field::Satoshi::from(sat))?;
    }
    if !setup.assets.is_empty() {
        let mut list = field::AssetAmtW1::default();
        for (serial, amount) in &setup.assets {
            list.push(field::AssetAmt {
                serial: field::Fold64::from(*serial)?,
                amount: field::Fold64::from(*amount)?,
            })?;
        }
        balance.assets = list;
    }
    if !setup.diamonds.is_empty() {
        let names = setup
            .diamonds
            .iter()
            .map(|name| field::DiamondName::from_readable(name.as_bytes()))
            .collect::<Ret<Vec<_>>>()?;
        balance = write_diamond_holdings(&mut state, addr, &names, balance)?;
    }
    state.balance_set(addr, &balance.checked()?)?;
    Ok(())
}

/// Diamond-holdings write shared by the state.json setup and
/// `test.set_diamonds`. Each write replaces the holdings.
///
/// - rebuild the ownership form from the assigned names so its length
///   matches the recorded balance.
/// - previously held names dropped by this write are recycled: their
///   per-name record moves to the blackhole address (the on-chain recycle
///   target), so ownership checks against the old holder fail while the
///   record itself survives;
/// - every assigned name keeps its existing record fields beyond
///   status/address (engraving history — the law `hacd_move_one_diamond`
///   applies on-chain); the smelt record (`KEY_DIAMOND_SMELT`) is never
///   touched;
/// - `balance.diamond` is rewritten to the form length (count == form).
///
/// The caller owns the rest of the balance and the final `balance_set`.
pub(super) fn write_diamond_holdings(
    state: &mut CoreState<'_>,
    addr: &Address,
    names: &[field::DiamondName],
    mut balance: field::Balance,
) -> Ret<field::Balance> {
    // Release every previously held name this write drops.
    if let Some(prior) = state.diamond_owned(addr)? {
        for prior_name in prior.names.as_ref().chunks_exact(field::DiamondName::SIZE) {
            let name = field::DiamondName::from(
                prior_name.try_into().expect("diamond name has fixed width"),
            );
            if names.contains(&name) {
                continue;
            }
            if let Some(mut sto) = state.diamond(&name)? {
                sto.address = base::corestate::BLACKHOLE_ADDR;
                state.diamond_set(&name, &sto);
            }
        }
    }
    // Fresh owned form; assignment preserves existing record history.
    let mut form = field::DiamondOwnedForm::default();
    for name in names {
        let sto = match state.diamond(name)? {
            Some(existing) => field::DiamondSto {
                status: base::corestate::DIAMOND_STATUS_NORMAL,
                address: *addr,
                ..existing
            },
            None => field::DiamondSto {
                status: base::corestate::DIAMOND_STATUS_NORMAL,
                address: *addr,
                ..Default::default()
            },
        };
        state.diamond_set(name, &sto);
        form.push_one(name)?;
    }
    if names.is_empty() {
        state.diamond_owned_del(addr);
    } else {
        state.diamond_owned_set(addr, &form);
    }
    balance.diamond =
        field::DiamondNumberAuto::from_diamond(&field::DiamondNumber::from(names.len() as u32));
    Ok(balance)
}

// ============================================================================
// fitsh literals (--args / storage key-value)
// ============================================================================

/// Parse one `--args`-style fitsh literal: decimal integer (`u64`, then
/// `u128`), `0x` hex bytes, or a readable address.
pub fn parse_fitsh_literal(text: &str, policy: &chain_policy::ChainPolicy) -> Ret<Value> {
    let text = text.trim();
    if let Some(hexpart) = text.strip_prefix("0x") {
        let bytes = hex::decode(hexpart)
            .map_err(|_| sys::Error::fault(format!("literal '{}' has invalid hex", text)))?;
        return Ok(Value::Bytes(bytes));
    }
    if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) {
        if let Ok(v) = text.parse::<u64>() {
            return Ok(Value::U64(v));
        }
        if let Ok(v) = text.parse::<u128>() {
            return Ok(Value::U128(v));
        }
        return fail!("literal '{}' is too large for u128", text);
    }
    if let Ok(addr) = Address::from_readable(text, policy.context()) {
        return Ok(Value::Address(addr));
    }
    fail!(
        "literal '{}' is not an integer, 0x-bytes or readable address",
        text
    )
}
