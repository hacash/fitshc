//! `fitshc update`: unsigned contract upgrade transaction (diff edit).
//!
//! Protocol note: `ContractUpdate.edit` is a **delta** against the on-chain
//! contract. fitshc has no chain lookup, so `--old <old.code>` is required
//! (the previously deployed artifact). Fee is charged on `edit` wire bytes,
//! not the full new `.code`. The tx is assembled unsigned (no broadcast).

use super::*;
use base::types::TxSign;
use field::*;
use serde_json::json;
use std::fs;
// Decode/Encode come through field::*.

pub(super) fn cmd_update(
    args: &[String],
    policy: &chain_policy::ChainPolicy,
) -> Result<(), String> {
    let mut unit: Option<String> = None;
    let mut old_path: Option<PathBuf> = None;
    let mut by_cli: Option<String> = None;
    let mut to_cli: Option<String> = None;
    let mut debug = false;
    let mut saw_release = false;
    let mut target_dir: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let take = |args: &[String], i: &mut usize, flag: &str| -> Result<String, String> {
            *i += 1;
            args.get(*i)
                .cloned()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--unit" => {
                let name = take(args, &mut i, "--unit")?;
                if unit.is_some() {
                    return Err("update takes one unit".into());
                }
                unit = Some(name);
            }
            "--old" => old_path = Some(PathBuf::from(take(args, &mut i, "--old")?)),
            "--by" => by_cli = Some(take(args, &mut i, "--by")?),
            "--to" => to_cli = Some(take(args, &mut i, "--to")?),
            "--target" => target_dir = Some(PathBuf::from(take(args, &mut i, "--target")?)),
            "--debug" => {
                if saw_release {
                    return Err("--debug and --release are mutually exclusive".into());
                }
                debug = true;
            }
            "--release" => {
                if debug {
                    return Err("--debug and --release are mutually exclusive".into());
                }
                saw_release = true;
            }
            "--help" | "-h" => {
                println!(
                    "fitshc update --unit Name --old <old.code> --by addr [--to addr]\n\
                     Build an UNSIGNED contract upgrade tx (diff edit vs --old).\n\
                     Does not sign or broadcast. Fee is on edit bytes, not full code.\n\
                     Example after build:\n\
                     \x20  fitshc update --unit App --old target/release/App.code.bak \\\n\
                     \x20      --by 1MzNY1oA3kfgYi75zquj3SRUPYztzXHzK9 --to <contract-addr>"
                );
                return Ok(());
            }
            other if other.starts_with("--") => {
                return Err(format!("unknown flag '{other}' for `fitshc update`"));
            }
            other => {
                if unit.is_some() {
                    return Err(format!("unexpected argument '{other}'"));
                }
                unit = Some(other.to_string());
            }
        }
        i += 1;
    }
    let old_path = old_path.ok_or(
        "update needs --old <old.code> (ContractUpdate.edit is a delta vs the \
         on-chain contract; fitshc has no chain query — pass the previously \
         deployed .code)",
    )?;
    let cwd = env::current_dir().map_err(|e| format!("current dir: {e}"))?;
    if let Some(name) = &unit {
        check_path_safe_name("unit name", name)?;
    }
    let flavor = flavor_of(debug);
    let fcfg = fitshcfg::load_flavored(&cwd, flavor, policy)?;
    let flavor_dir = artifact_dir(&fcfg, target_dir.as_deref(), debug)?;
    let flavor_name = if debug { "debug" } else { "release" };
    let unit = match unit.or(fcfg.main_unit.clone()) {
        Some(name) => name,
        None => sole_stem(&flavor_dir, ".code", |_| true)?,
    };
    let new_path = flavor_dir.join(format!("{unit}.code"));
    let new_bytes = fs::read(&new_path).map_err(|e| {
        format!(
            "reading {}: {e} — run `fitshc build{}` first",
            new_path.display(),
            if debug { " --debug" } else { "" }
        )
    })?;
    let old_bytes =
        fs::read(&old_path).map_err(|e| format!("reading --old {}: {e}", old_path.display()))?;
    let (old_sto, old_used) =
        fitshc::vm::contract::ContractSto::decode(&old_bytes, policy.context())
            .map_err(|e| format!("decode --old {}: {e}", old_path.display()))?;
    if old_used != old_bytes.len() {
        return Err(format!(
            "--old {}: trailing bytes after the contract",
            old_path.display()
        ));
    }
    let (new_sto, new_used) =
        fitshc::vm::contract::ContractSto::decode(&new_bytes, policy.context())
            .map_err(|e| format!("decode {}: {e}", new_path.display()))?;
    if new_used != new_bytes.len() {
        return Err(format!(
            "{}: trailing bytes after the contract",
            new_path.display()
        ));
    }
    let new_revision = old_sto
        .metas
        .revision
        .uint()
        .checked_add(1)
        .ok_or("revision overflow")?;
    let edit = fitshc::deploy::build_update_payload(&old_sto, &new_sto, new_revision)?;
    let edit_bytes = Encode::encode(&edit);
    let charge = edit_bytes.len() as u64;
    let quote = if fcfg.deploy_protocol_cost.is_none() {
        #[cfg(not(feature = "online-quote"))]
        return Err("set [deploy] protocol_cost or enable the online-quote feature".into());
        #[cfg(feature = "online-quote")]
        {
            let api = fcfg.node_api.clone().ok_or_else(|| {
                "update needs [node] api to quote a storage fee, or [deploy] protocol_cost"
                    .to_string()
            })?;
            Some(fitshc::deploy::fetch_update_quote(&api, charge)?)
        }
    } else {
        None
    };
    let selected = fitshc::deploy::select_price(
        quote.as_ref(),
        fcfg.deploy_periods,
        fcfg.deploy_protocol_cost.clone(),
    )?;
    let fee_text = fcfg
        .deploy_fee
        .clone()
        .unwrap_or_else(|| "1hac".to_string());
    let fee = fitshc::amount_lit::parse_amount_lit(fee_text.as_str())
        .map_err(|e| format!("invalid [deploy] fee: {e}"))?;
    let gas_max = fcfg.deploy_gas_max.unwrap_or(8);
    let by_text = by_cli
        .or(fcfg.deploy_by.clone())
        .ok_or("update needs --by or [deploy] by")?;
    let by =
        Address::from_readable(&by_text, policy.context()).map_err(|e| format!("--by: {e}"))?;
    let to_text = to_cli
        .or_else(|| fcfg.addr.get(&unit).map(|a| a.to_readable()))
        .ok_or_else(|| {
            format!(
                "update needs --to <contract-addr>, or [addr] {unit} / [deploy] target in fitsh.toml"
            )
        })?;
    let to =
        Address::from_readable(&to_text, policy.context()).map_err(|e| format!("--to: {e}"))?;
    let timestamp = transaction_timestamp();
    let cost = if let (Some(q), Some(base)) = (&quote, selected.u232) {
        let (price, delta) = fitshc::deploy::settle_price(
            base,
            q.floor_purity,
            fitshc::deploy::PRICE_SETTLE_ROUNDS,
            |amount| {
                let trial = fitshc::deploy::assemble_update_tx(
                    by,
                    &fee,
                    gas_max,
                    timestamp,
                    amount.clone(),
                    to,
                    edit.clone(),
                    policy,
                )?;
                Ok(base::types::TxProtocol::fee_purity(&trial, policy))
            },
        )?;
        if delta.is_some() {
            eprintln!("fitshc: warning: update price did not settle, using {price}");
        }
        price
    } else {
        selected.amount.clone()
    };
    let tx = fitshc::deploy::assemble_update_tx(
        by,
        &fee,
        gas_max,
        timestamp,
        cost.clone(),
        to,
        edit,
        policy,
    )?;
    let sign_hash = hex::encode(tx.hash().as_bytes());
    let tx_bytes = tx.encode();
    let doc = json!({
        "unit": unit,
        "to": to.to_readable(),
        "by": by.to_readable(),
        "fee": fee_text,
        "gas_max": gas_max,
        "protocol_cost": cost.to_string(),
        "edit_bytes": charge,
        "new_revision": new_revision,
        "old_code": old_path.display().to_string(),
        "id": hex::encode(tx.id().as_bytes()),
        "hash": sign_hash,
        "sign_by": "hash",
        "sign_hash": sign_hash,
        "flavor": flavor_name,
        "tx": hex::encode(&tx_bytes),
    });
    let mut txn = fitshc::publish::Publish::new();
    txn.stage(&flavor_dir, &format!("{unit}.update.tx"), tx_bytes);
    txn.stage(
        &flavor_dir,
        &format!("{unit}.update.json"),
        serde_json::to_string_pretty(&doc)
            .unwrap_or_default()
            .into_bytes(),
    );
    txn.commit()?;
    println!(
        "Update {unit}: to {}, cost {cost} (edit {charge} bytes) — UNSIGNED (no broadcast)",
        to.to_readable()
    );
    println!("Generated: {}/{unit}.update.tx", flavor_dir.display());
    println!("Sign hash: {sign_hash}");
    Ok(())
}
