//! Keep the contract payload identical in developer simulations and mainnet exports.
use field::{Address, Amount};
use vmwire::contract::{ContractDeploy, ContractUpdate};
use vmwire::rt::{
    ContractAbstCallList, ContractAddrReplaceAt, ContractAddrReplaceAtList, ContractEdit,
    ContractSto, ContractUserFuncList,
};

pub(super) fn deploy_action(
    protocol_cost: Amount,
    nonce: u32,
    construct_argv: Vec<u8>,
    sto: ContractSto,
) -> Result<ContractDeploy, String> {
    Ok(ContractDeploy {
        protocol_cost,
        nonce: field::Uint4::from(nonce),
        construct_argv: field::BytesW2::from(construct_argv)
            .map_err(|e| format!("construct argv too large: {e}"))?,
        contract: sto,
        marks: Default::default(),
    })
}

pub(super) fn update_action(
    protocol_cost: Amount,
    address: Address,
    edit: ContractEdit,
) -> ContractUpdate {
    ContractUpdate {
        protocol_cost,
        address,
        edit,
        marks: Default::default(),
    }
}

/// Derive the `ContractEdit` payload that turns `old` into `new` at revision
/// `new_revision`.
///
/// The wire format is a **delta**, not a replacement: `ContractUpdate.edit` is
/// applied to the stored contract by `ContractSto::apply_edit`, and the
/// executor classifies the result as a structural `Change` or a purely
/// additive `Append` (which decides which on-chain authorization hook runs).
/// This builder mirrors `apply_edit` exactly:
///
/// - **inherit** is immutable after deployment (any difference is refused —
///   the wire fields exist but the executor rejects them);
/// - **library** slots compare positionally (`library_replace_at`); a longer
///   list appends its tail (`library_add`); a shorter list has no wire form
///   and is refused;
/// - **functions merge by sign**: a byte-identical entry is *omitted* (so a
///   purely additive edit keeps `did_structural_change == false` and rides
///   the `Append` hook), a differing entry is a replacement, a new sign is an
///   append; a removed sign has no wire form and is refused;
/// - **abst calls** merge the same way (any abst entry marks the edit
///   structural, per the executor);
/// - **calc kernels** never activate (`calcfuncs` must stay empty) and
///   `morextend` must stay zero.
///
/// The revision must be `old.metas.revision + 1` (the executor's only input
/// for the new revision); the caller reads it from the chain.
pub fn build_update_payload(
    old: &ContractSto,
    new: &ContractSto,
    new_revision: u16,
) -> Result<ContractEdit, String> {
    if old.inherit.as_list() != new.inherit.as_list() {
        return Err("contract inherit cannot be changed after deployment".to_string());
    }
    if new.morextend.uint() != 0 {
        return Err("contract morextend must stay zero".to_string());
    }
    if !new.calcfuncs.as_list().is_empty() {
        return Err("calc kernels are not activatable (calcfuncs must stay empty)".to_string());
    }
    let mut edit = ContractEdit {
        new_revision: field::Uint2::from(new_revision),
        ..Default::default()
    };

    // ---- library links ----
    let old_libs = old.library.as_list();
    let new_libs = new.library.as_list();
    if new_libs.len() < old_libs.len() {
        return Err(format!(
            "update cannot remove library links ({} -> {} entries; the wire has no removal)",
            old_libs.len(),
            new_libs.len()
        ));
    }
    let mut lib_replaces = Vec::new();
    for (idx, (o, n)) in old_libs.iter().zip(new_libs.iter()).enumerate() {
        if o != n {
            let slot = u8::try_from(idx)
                .map_err(|_| format!("library slot {idx} exceeds the u8 wire index"))?;
            lib_replaces.push(ContractAddrReplaceAt {
                idx: field::Uint1::from(slot),
                addr: *n,
            });
        }
    }
    let lib_add: Vec<_> = new_libs.iter().skip(old_libs.len()).copied().collect();
    edit.library_replace_at = ContractAddrReplaceAtList::from(lib_replaces)
        .map_err(|e| format!("library replacements: {e}"))?;
    edit.library_add =
        vmwire::rt::ContractAddrListW1::from(lib_add).map_err(|e| format!("library adds: {e}"))?;

    // ---- abstract hooks ----
    let mut abst: Vec<_> = Vec::new();
    for n in new.abstcalls.as_list() {
        match old.abstcalls.as_list().iter().find(|o| o.sign == n.sign) {
            Some(o) if o == n => {}          // identical: keep the edit additive
            Some(_) => abst.push(n.clone()), // replacement
            None => abst.push(n.clone()),    // append
        }
    }
    for o in old.abstcalls.as_list() {
        if !new.abstcalls.as_list().iter().any(|n| n.sign == o.sign) {
            return Err(format!(
                "update cannot remove the abstract hook 0x{} (the wire has no removal)",
                hex::encode(o.sign.as_bytes())
            ));
        }
    }
    edit.abstcalls =
        ContractAbstCallList::from(abst).map_err(|e| format!("abstract hooks: {e}"))?;

    // ---- user functions ----
    let mut funcs: Vec<_> = Vec::new();
    for n in new.userfuncs.as_list() {
        match old.userfuncs.as_list().iter().find(|o| o.sign == n.sign) {
            Some(o) if o == n => {}           // identical: keep the edit additive
            Some(_) => funcs.push(n.clone()), // replacement (structural)
            None => funcs.push(n.clone()),    // append (additive)
        }
    }
    for o in old.userfuncs.as_list() {
        if !new.userfuncs.as_list().iter().any(|n| n.sign == o.sign) {
            return Err(format!(
                "update cannot remove the user function 0x{} (the wire has no removal)",
                hex::encode(o.sign.as_bytes())
            ));
        }
    }
    edit.userfuncs =
        ContractUserFuncList::from(funcs).map_err(|e| format!("user functions: {e}"))?;

    if edit.inherit_add.as_list().is_empty()
        && edit.inherit_replace_at.as_list().is_empty()
        && edit.library_add.as_list().is_empty()
        && edit.library_replace_at.as_list().is_empty()
        && edit.abstcalls.as_list().is_empty()
        && edit.userfuncs.as_list().is_empty()
        && edit.calcfuncs.as_list().is_empty()
    {
        return Err(
            "no differences between the stored contract and the update source \
             (the edit payload must not be empty)"
                .to_string(),
        );
    }
    Ok(edit)
}
