//! compile-time name table and transaction assembly for the test runner.
//!
//! Names resolve only here: account names and deployed contract names →
//! addresses (PLAN observation surface). Transactions are standard wire objects built and
//! signed exactly like production ones (`StdTransaction` + `fill_sign_account`),
//! so the simulation chain executes them unmodified.
//!
//! Addrlist layout (PLAN): `[0]` = the `by` account, then the contracts the
//! call body touches (first-appearance order), then signers not already
//! present. The lib table handed to `crate::vm::fitshc::call_body` mirrors this
//! list, so CALLEXT indices equal addrlist indices.

use hvm_address::VmPolicyExt as _;
use std::collections::BTreeMap;

use crate::contract_actions::{deploy_action, update_action};

use crate::vm::contract::{ContractEdit, ContractSto};
use crate::vm::fitshc::call_body::CallBodyLib;
use accounts::Account;
use base::types::{TX_TYPE_3, TxSign};
pub use devchain::StandardTx as StdTransaction;
use devchain::{ChainAction, Transaction};
use field::{Address, Amount};
use protocol::guard::{Blob, Message, RequiredSigners};
use protocol::transfer::{
    TransferAssetFromTo, TransferAssetTo, TransferHacFromTo, TransferHacTo, TransferHacdFromTo,
    TransferSatFromTo, TransferSatTo,
};

use vmwire::contract::{ContractMainCall, P2SHScriptProve};

type Builder = base::types::TxBuilder<ChainAction, devchain::DevPrelude>;

/// The built-in account every file falls back to.
pub const CALLER_NAME: &str = "caller";
pub const CALLER_PASS: &str = "fitshc-caller";

/// Compile-time name table: account names and contract names → addresses.
///
/// the table also carries the world-layer base
/// (`state.json` `names`). Fixed anchors with ACCOUNT-version addresses have
/// no passphrase — they live in the third map `passless` (the "Account
/// passphrase Option" landing: pass-missing entries sit alongside pass
/// entries, the `accounts` value type stays untouched, and the frozen
/// track's consumer surface is unchanged). They resolve everywhere `addr_of`
/// does (resolution projection) but can never sign: `account()` reports them
/// with the decision 5 signing-time fault text.
#[derive(Clone)]
pub struct Names {
    pub policy: chain_policy::ChainPolicy,
    pub accounts: BTreeMap<String, Account>,
    pub contracts: BTreeMap<String, Address>,
    /// Fixed world-layer anchors with account-version addresses and no
    /// passphrase. Empty on the frozen track.
    pub passless: BTreeMap<String, Address>,
}

impl Names {
    pub fn new(policy: chain_policy::ChainPolicy) -> Self {
        Self {
            policy,
            accounts: BTreeMap::new(),
            contracts: BTreeMap::new(),
            passless: BTreeMap::new(),
        }
    }
    /// Empty table with only the built-in `caller` account.
    pub fn with_caller(policy: &chain_policy::ChainPolicy) -> Result<Self, String> {
        let mut me = Names::new(policy.clone());
        me.add_account(CALLER_NAME, CALLER_PASS.as_bytes().to_vec(), 0)?;
        Ok(me)
    }

    pub fn add_account(&mut self, name: &str, pass: Vec<u8>, line: u32) -> Result<(), String> {
        if self.accounts.contains_key(name)
            || self.contracts.contains_key(name)
            || self.passless.contains_key(name)
        {
            return Err(format!(
                "line {line}: duplicate name '{name}' (accounts and contracts share one namespace)"
            ));
        }
        let pass = String::from_utf8(pass)
            .map_err(|_| format!("line {line}: account '{name}' passphrase must be UTF-8"))?;
        let acc = Account::create_by(&pass).map_err(|e| {
            format!("line {line}: account '{name}' cannot be derived from its passphrase: {e}")
        })?;
        self.accounts.insert(name.to_string(), acc);
        Ok(())
    }

    pub fn set_contract(&mut self, name: &str, addr: Address, line: u32) -> Result<(), String> {
        if self.accounts.contains_key(name) || self.passless.contains_key(name) {
            return Err(format!(
                "line {line}: contract name '{name}' collides with an account name"
            ));
        }
        self.contracts.insert(name.to_string(), addr);
        Ok(())
    }

    /// Bind a fixed anchor with an account-version address and no passphrase
    /// (REFACTOR-LIST §4.4: passless account entries). Resolves through
    /// [`Names::addr_of`]; signing faults in [`Names::account`].
    pub fn add_passless(&mut self, name: &str, addr: Address, line: u32) -> Result<(), String> {
        if self.accounts.contains_key(name)
            || self.contracts.contains_key(name)
            || self.passless.contains_key(name)
        {
            return Err(format!(
                "line {line}: duplicate name '{name}' (accounts and contracts share one namespace)"
            ));
        }
        self.passless.insert(name.to_string(), addr);
        Ok(())
    }

    /// Declaration-layer override (REFACTOR-LIST same-name in-place replace):
    /// clear the name from every table, then bind per the declared form.
    /// A section-level `account X = "pass"` replacing a world-layer anchor of
    /// either form is the sanctioned override — not a redeclaration.
    pub fn override_account(&mut self, name: &str, pass: Vec<u8>, line: u32) -> Result<(), String> {
        self.remove_name(name);
        self.add_account(name, pass, line)
    }

    /// Declaration-layer contract override (same-name deploy / explicit
    /// library replacing a world-layer binding).
    pub fn override_contract(
        &mut self,
        name: &str,
        addr: Address,
        line: u32,
    ) -> Result<(), String> {
        self.remove_name(name);
        self.set_contract(name, addr, line)
    }

    fn remove_name(&mut self, name: &str) {
        self.accounts.remove(name);
        self.contracts.remove(name);
        self.passless.remove(name);
    }

    /// Address of an account or contract name (for `addr(<name>)` and annotations).
    pub fn addr_of(&self, name: &str) -> Option<Address> {
        if let Some(acc) = self.accounts.get(name) {
            return Some(self.policy.account_address(*acc.address()));
        }
        if let Some(addr) = self.passless.get(name) {
            return Some(*addr);
        }
        self.contracts.get(name).copied()
    }

    pub fn account(&self, name: &str) -> Result<&Account, String> {
        if let Some(acc) = self.accounts.get(name) {
            return Ok(acc);
        }
        if self.passless.contains_key(name) {
            // Decision 5: a no-passphrase world anchor selected
            // as by/signer = signing-time runtime fault — no compile-time
            // check exists by design.
            return Err(format!(
                "account '{name}' is a fixed world-layer anchor without a passphrase; \
                 it cannot sign (test.by / test.signers need a pass-derived account)"
            ));
        }
        Err(format!("unknown account '{name}'"))
    }
}

/// Build the addrlist per PLAN order and the aligned lib table.
///
/// `contracts_used` lists contract names in first-appearance order (the same
/// order the runner passed to `compile_call_body`).
pub fn call_addrlist(
    names: &Names,
    by: &str,
    signers: &[String],
    contracts_used: &[String],
) -> Result<(Vec<Address>, Vec<CallBodyLib>), String> {
    let main = names
        .addr_of(by)
        .ok_or_else(|| format!("unknown account '{by}' for call 'by'"))?;
    let mut addrs = vec![main];
    for name in contracts_used {
        let addr = names
            .addr_of(name)
            .ok_or_else(|| format!("unknown contract '{name}' used in call body"))?;
        if !addrs.contains(&addr) {
            addrs.push(addr);
        }
    }
    for signer in signers {
        let addr = names
            .addr_of(signer)
            .ok_or_else(|| format!("unknown account '{signer}' in signers"))?;
        if !addrs.contains(&addr) {
            addrs.push(addr);
        }
    }
    // Lib table mirrors the addrlist; slot 0 (the by account) is an
    // addressless dummy binding no call body can reference by name.
    let mut libs = vec![CallBodyLib {
        name: "__main__".to_string(),
        slot: 0,
        addr: None,
    }];
    for (i, addr) in addrs.iter().enumerate().skip(1) {
        // Only contracts get a real binding; signer accounts occupy their
        // addrlist slot as addressless dummies (lib addresses must be
        // CONTRACT-type, and no call body can name them anyway).
        let name = names
            .contracts
            .iter()
            .find(|(_, a)| *a == addr)
            .map(|(n, _)| n.clone())
            .unwrap_or_else(|| format!("__acct_{}", addr.to_readable()));
        let addr = if names.policy.is_contract(addr) {
            Some(*addr)
        } else {
            None
        };
        libs.push(CallBodyLib {
            name,
            slot: i as u8,
            addr,
        });
    }
    Ok((addrs, libs))
}

/// One same-tx transfer attached to a main-call submission.
///
/// The minimal multi-action shape is **1 main call + N transfers** in one
/// type-3 transaction, in declaration order. Only the three "from the
/// transaction main address" transfer actions are exposed — no arbitrary
/// action types, no action scripts.
///
/// Production topology allows both positions: `TransferHacTo` /
/// `TransferSatTo` / `TransferAssetTo` are `CALL`-scope actions whose `top`
/// rule is `None`, and `ContractMainCall` is `AST` scope (also top-legal), so
/// neither ordering needs a protocol change
/// (`protocol::level::tests::deploy_transfer_main_call_is_the_pool_funding_combination`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransferSpec {
    /// `TransferHacTo` (kind 1): main → `to`, `amount` HAC.
    Hac { to: Address, amount: Amount },
    /// `TransferSatTo` (kind 10): main → `to`, `satoshi` SAT.
    Sat { to: Address, satoshi: u64 },
    /// `TransferAssetTo` (kind 17): main → `to`, `atoms` atoms of `serial`.
    Asset {
        to: Address,
        serial: u64,
        atoms: u64,
    },
    /// `TransferHacFromTo` (kind 14): `from` → `to`.
    HacFromTo {
        from: Address,
        to: Address,
        amount: Amount,
    },
    /// `TransferSatFromTo` (kind 12): `from` → `to`.
    SatFromTo {
        from: Address,
        to: Address,
        satoshi: u64,
    },
    /// `TransferAssetFromTo` (kind 19): `from` → `to`.
    AssetFromTo {
        from: Address,
        to: Address,
        serial: u64,
        atoms: u64,
    },
}

impl TransferSpec {
    /// The destination address (addrlist bookkeeping for the caller).
    pub fn to(&self) -> &Address {
        match self {
            TransferSpec::Hac { to, .. }
            | TransferSpec::Sat { to, .. }
            | TransferSpec::Asset { to, .. }
            | TransferSpec::HacFromTo { to, .. }
            | TransferSpec::SatFromTo { to, .. }
            | TransferSpec::AssetFromTo { to, .. } => to,
        }
    }

    /// Source address of a FromTo transfer.
    pub fn from_addr(&self) -> Option<&Address> {
        match self {
            TransferSpec::HacFromTo { from, .. }
            | TransferSpec::SatFromTo { from, .. }
            | TransferSpec::AssetFromTo { from, .. } => Some(from),
            _ => None,
        }
    }

    fn to_action(&self) -> Result<ChainAction, String> {
        Ok(match self {
            TransferSpec::Hac { to, amount } => {
                ChainAction::TransferHacTo(TransferHacTo::new((*to).into(), amount.clone()))
            }
            TransferSpec::Sat { to, satoshi } => ChainAction::TransferSatTo(TransferSatTo::new(
                (*to).into(),
                field::Satoshi::from(*satoshi),
            )),
            TransferSpec::Asset { to, serial, atoms } => ChainAction::TransferAssetTo(
                TransferAssetTo::new((*to).into(), asset_amt(*serial, *atoms)?),
            ),
            TransferSpec::HacFromTo { from, to, amount } => ChainAction::TransferHacFromTo(
                TransferHacFromTo::new((*from).into(), (*to).into(), amount.clone()),
            ),
            TransferSpec::SatFromTo { from, to, satoshi } => {
                ChainAction::TransferSatFromTo(TransferSatFromTo::new(
                    (*from).into(),
                    (*to).into(),
                    field::Satoshi::from(*satoshi),
                ))
            }
            TransferSpec::AssetFromTo {
                from,
                to,
                serial,
                atoms,
            } => ChainAction::TransferAssetFromTo(TransferAssetFromTo::new(
                (*from).into(),
                (*to).into(),
                asset_amt(*serial, *atoms)?,
            )),
        })
    }
}

fn type3(main: Address, fee: &Amount, timestamp: u64, gas_max: u8) -> Result<Builder, String> {
    let mut tx =
        Builder::standard_by(TX_TYPE_3, main, fee.clone(), timestamp).map_err(|e| e.to_string())?;
    tx.set_gas_max(gas_max).map_err(|e| e.to_string())?;
    Ok(tx)
}

fn standard(tx: Builder) -> Result<StdTransaction, String> {
    match tx.build() {
        Transaction::Standard(tx) => Ok(tx),
        Transaction::Prelude(_) => Err("expected a type-3 transaction".into()),
    }
}

fn asset_amt(serial: u64, atoms: u64) -> Result<field::AssetAmt, String> {
    Ok(field::AssetAmt {
        serial: field::Fold64::from(serial).map_err(|e| format!("asset serial: {e}"))?,
        amount: field::Fold64::from(atoms).map_err(|e| format!("asset atoms: {e}"))?,
    })
}

/// Assemble and sign one ContractMainCall transaction.
#[allow(clippy::too_many_arguments)]
pub fn build_call_tx(
    names: &Names,
    by: &str,
    signers: &[String],
    gas_max: u8,
    fee: &Amount,
    messages: &[Vec<u8>],
    blobs: &[Vec<u8>],
    p2sh_proves: &[P2SHScriptProve],
    transfers_before: &[TransferSpec],
    transfers_after: &[TransferSpec],
    main_codes: Vec<u8>,
    addrlist: Vec<Address>,
    timestamp: u64,
) -> Result<StdTransaction, String> {
    let main = names
        .addr_of(by)
        .ok_or_else(|| format!("unknown account '{by}' for call 'by'"))?;
    let mut tx = type3(main, fee, timestamp, gas_max)?;
    let addresses =
        field::AddrOrList::from_list(addrlist).map_err(|e| format!("addrlist invalid: {e}"))?;

    // Static signers ride a RequiredSigners action (E in D = R0 ∪ E), using
    // addrlist references so the wire stays compact. The `by` account is
    // already an intrinsic signer — listing it again is a protocol overlap.
    if !signers.is_empty() {
        let mut ptrs = Vec::new();
        for signer in signers {
            let addr = names
                .addr_of(signer)
                .ok_or_else(|| format!("unknown account '{signer}' in signers"))?;
            if addr == main {
                continue;
            }
            let idx = addresses
                .to_list()
                .iter()
                .position(|a| a == &addr)
                .ok_or_else(|| {
                    format!("signer '{signer}' missing from the addrlist (internal error)")
                })?;
            ptrs.push(field::AddrOrPtr::from_ptr(idx as u8));
        }
        if !ptrs.is_empty() {
            let act = RequiredSigners::create_by(ptrs).map_err(|e| format!("signers: {e}"))?;
            tx.push_action(ChainAction::RequiredSigners(act))
                .map_err(|e| e.to_string())?;
        }
    }
    tx.set_addrlist(addresses).map_err(|e| e.to_string())?;
    for msg in messages {
        let data =
            field::BytesW1::from(msg.clone()).map_err(|e| format!("message too large: {e}"))?;
        let act = Message::new(data);
        tx.push_action(ChainAction::Message(act))
            .map_err(|e| e.to_string())?;
    }
    for blob in blobs {
        let data =
            field::BytesW2::from(blob.clone()).map_err(|e| format!("blob too large: {e}"))?;
        let act = Blob::new(data);
        tx.push_action(ChainAction::Blob(act))
            .map_err(|e| e.to_string())?;
    }
    // P2SH unlock proofs (kind 46, TOP) sit before transfers so
    // `run_transfer_authorize` sees the scriptmh in `p2sh_set`.
    for prove in p2sh_proves {
        tx.push_action(ChainAction::P2SHScriptProve(prove.clone()))
            .map_err(|e| e.to_string())?;
    }
    // attached transfers keep their declaration order and sit on the
    // declared side of the main call. The whole transaction is atomic in the
    // production executor (a failed action rolls the draft back), so a failing
    // transfer leaves the main call without effect and vice versa.
    for spec in transfers_before {
        tx.push_action(spec.to_action()?)
            .map_err(|e| e.to_string())?;
    }
    let call = ContractMainCall {
        marks: Default::default(),
        codeconf: field::Uint1::from(
            vmwire::rt::CodeConf::from_type(vmwire::rt::CodeType::Bytecode).raw(),
        ),
        codes: field::BytesW2::from(main_codes).map_err(|e| format!("main call: {e}"))?,
    };
    tx.push_action(ChainAction::ContractMainCall(call))
        .map_err(|e| e.to_string())?;
    for spec in transfers_after {
        tx.push_action(spec.to_action()?)
            .map_err(|e| e.to_string())?;
    }

    // Sign: by-account first (fee-hashed digest), then each declared signer.
    let by_acc = names.account(by)?;
    tx.fill_sign_account(by_acc, &names.policy)
        .map_err(|e| format!("signing as '{by}': {e}"))?;
    for signer in signers {
        if signer == by {
            continue;
        }
        let acc = names.account(signer)?;
        tx.fill_sign_account(acc, &names.policy)
            .map_err(|e| format!("signing as '{signer}': {e}"))?;
    }
    let tx = standard(tx)?;
    tx.verify_signature(&names.policy)
        .map_err(|e| format!("assembled transaction fails signature check: {e}"))?;
    Ok(tx)
}

pub use crate::contract_actions::build_update_payload;

/// Assemble and sign one ContractUpdate transaction.
///
/// Update scope is `TOP_ONLY_CAN_WITH_GUARD`: the transaction carries exactly
/// one non-guard top action (this update), so it must NOT be combined with
/// transfers or other top actions (`protocol::level::check_top_rule`). The
/// address is the deployed contract's address; the executor reads the stored
/// contract and applies `edit` to it.
// P1 exception (clippy::too_many_arguments): fitshc tx-construction / test-front parameter table (toolchain)
#[allow(clippy::too_many_arguments)]
pub fn build_update_tx(
    names: &Names,
    by: &str,
    gas_max: u8,
    fee: &Amount,
    protocol_cost: Amount,
    address: Address,
    edit: ContractEdit,
    timestamp: u64,
) -> Result<StdTransaction, String> {
    let main = names
        .addr_of(by)
        .ok_or_else(|| format!("unknown account '{by}' for update 'by'"))?;
    let unsigned = assemble_update_tx(main, fee, gas_max, timestamp, protocol_cost, address, edit)?;
    let mut tx = Builder::from_transaction(Transaction::Standard(unsigned));
    let by_acc = names.account(by)?;
    tx.fill_sign_account(by_acc, &names.policy)
        .map_err(|e| format!("signing update as '{by}': {e}"))?;
    let tx = standard(tx)?;
    tx.verify_signature(&names.policy)
        .map_err(|e| format!("update transaction fails signature check: {e}"))?;
    Ok(tx)
}

/// Assemble one ContractUpdate transaction and stop before the signature.
/// `TOP_ONLY_CAN_WITH_GUARD`: no transfers may be attached.
#[allow(clippy::too_many_arguments)]
pub fn assemble_update_tx(
    main: Address,
    fee: &Amount,
    gas_max: u8,
    timestamp: u64,
    protocol_cost: Amount,
    address: Address,
    edit: ContractEdit,
) -> Result<StdTransaction, String> {
    let mut tx = type3(main, fee, timestamp, gas_max)?;
    tx.push_action(ChainAction::ContractUpdate(update_action(
        protocol_cost,
        address,
        edit,
    )))
    .map_err(|e| e.to_string())?;
    standard(tx)
}

/// Assemble one ContractDeploy transaction and stop before the signature.
// P1 exception (clippy::too_many_arguments): fitshc tx-construction / test-front parameter table (toolchain)
#[allow(clippy::too_many_arguments)]
pub fn assemble_deploy_tx(
    main: Address,
    fee: &Amount,
    gas_max: u8,
    timestamp: u64,
    protocol_cost: Amount,
    nonce: u32,
    construct_argv: Vec<u8>,
    sto: ContractSto,
) -> Result<StdTransaction, String> {
    let mut tx = type3(main, fee, timestamp, gas_max)?;
    tx.push_action(ChainAction::ContractDeploy(deploy_action(
        protocol_cost,
        nonce,
        construct_argv,
        sto,
    )?))
    .map_err(|e| e.to_string())?;
    standard(tx)
}

/// Assemble one lockscript spend and stop before the signature.
/// The prove action comes first so a following transfer sees the script.
// P1 exception (clippy::too_many_arguments): fitshc tx-construction / test-front parameter table (toolchain)
#[allow(clippy::too_many_arguments)]
pub fn assemble_unlock_tx(
    main: Address,
    script: Address,
    fee: &Amount,
    gas_max: u8,
    timestamp: u64,
    prove: P2SHScriptProve,
    hac: &[(Address, Amount)],
    sat: &[(Address, u64)],
    asset: &[(Address, u64, u64)],
    diamonds: &[(Address, Vec<field::DiamondName>)],
    signers: &[Address],
) -> Result<StdTransaction, String> {
    let mut listed = vec![main];
    for signer in signers {
        if *signer != main && !listed.contains(signer) {
            listed.push(*signer);
        }
    }
    let mut tx = type3(main, fee, timestamp, gas_max)?;
    tx.set_addrlist(
        field::AddrOrList::from_list(listed.clone()).map_err(|e| format!("addrlist: {e}"))?,
    )
    .map_err(|e| e.to_string())?;
    let mut ptrs = Vec::new();
    for signer in signers {
        if *signer == main {
            continue;
        }
        let idx = listed
            .iter()
            .position(|a| a == signer)
            .ok_or("signer missing from the addrlist")?;
        ptrs.push(field::AddrOrPtr::from_ptr(idx as u8));
    }
    if !ptrs.is_empty() {
        let act = RequiredSigners::create_by(ptrs).map_err(|e| format!("signers: {e}"))?;
        tx.push_action(ChainAction::RequiredSigners(act))
            .map_err(|e| e.to_string())?;
    }
    tx.push_action(ChainAction::P2SHScriptProve(prove))
        .map_err(|e| e.to_string())?;
    for (to, amount) in hac {
        tx.push_action(ChainAction::TransferHacFromTo(TransferHacFromTo::new(
            script.into(),
            (*to).into(),
            amount.clone(),
        )))
        .map_err(|e| e.to_string())?;
    }
    for (to, amount) in sat {
        tx.push_action(ChainAction::TransferSatFromTo(TransferSatFromTo::new(
            script.into(),
            (*to).into(),
            field::Satoshi::from(*amount),
        )))
        .map_err(|e| e.to_string())?;
    }
    for (to, serial, atoms) in asset {
        tx.push_action(ChainAction::TransferAssetFromTo(TransferAssetFromTo::new(
            script.into(),
            (*to).into(),
            asset_amt(*serial, *atoms)?,
        )))
        .map_err(|e| e.to_string())?;
    }
    for (to, names) in diamonds {
        let list = field::DiamondNameListMax200::from(names.clone())
            .map_err(|e| format!("diamonds: {e}"))?;
        tx.push_action(ChainAction::TransferHacdFromTo(TransferHacdFromTo::new(
            script.into(),
            (*to).into(),
            list,
        )))
        .map_err(|e| e.to_string())?;
    }
    standard(tx)
}

/// One address that must sign the unsigned transaction, and the hash it signs.
pub struct SignerHash {
    pub address: String,
    pub sign_hash: String,
    /// Main address signs `hash()`. Every other declared signer signs `id()`.
    pub sign_by: &'static str,
}

pub fn signer_hashes(tx: &StdTransaction, main: &Address, signers: &[Address]) -> Vec<SignerHash> {
    let hash = hex::encode(tx.hash().as_bytes());
    let id = hex::encode(tx.id().as_bytes());
    let mut out = vec![SignerHash {
        address: main.to_readable(),
        sign_hash: hash,
        sign_by: "hash",
    }];
    for signer in signers {
        if signer == main {
            continue;
        }
        out.push(SignerHash {
            address: signer.to_readable(),
            sign_hash: id.clone(),
            sign_by: "id",
        });
    }
    out
}

/// Hex of the main signer’s fee-inclusive digest (`hash()`).
pub fn main_sign_hash(tx: &StdTransaction) -> String {
    hex::encode(tx.hash().as_bytes())
}

/// Assemble and sign one ContractDeploy transaction.
// P1 exception (clippy::too_many_arguments): fitshc tx-construction / test-front parameter table (toolchain)
#[allow(clippy::too_many_arguments)]
pub fn build_deploy_tx(
    names: &Names,
    by: &str,
    gas_max: u64,
    fee: &Amount,
    protocol_cost: Amount,
    nonce: u32,
    construct_argv: Vec<u8>,
    sto: crate::vm::contract::ContractSto,
    timestamp: u64,
) -> Result<StdTransaction, String> {
    let main = names
        .addr_of(by)
        .ok_or_else(|| format!("unknown account '{by}' for deploy 'by'"))?;
    let gas = field::Uint1::from_usize(gas_max as usize)
        .map_err(|e| format!("deploy gas_max out of range: {e}"))?
        .uint();
    let unsigned = assemble_deploy_tx(
        main,
        fee,
        gas,
        timestamp,
        protocol_cost,
        nonce,
        construct_argv,
        sto,
    )?;
    let mut tx = Builder::from_transaction(Transaction::Standard(unsigned));
    let by_acc = names.account(by)?;
    tx.fill_sign_account(by_acc, &names.policy)
        .map_err(|e| format!("signing deploy as '{by}': {e}"))?;
    let tx = standard(tx)?;
    tx.verify_signature(&names.policy)
        .map_err(|e| format!("deploy transaction fails signature check: {e}"))?;
    Ok(tx)
}
