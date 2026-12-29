//! Static host policy for the persistent dev chain, diagnostics and local sandboxes.

use base::params::ParamTable;
use hvm::gas::GasExtra;
#[cfg(feature = "mainnet")]
use hvm::rt::Bytecode;
use hvm::rt::{GasTable, SpaceCap};
use hvm::HvmConfig;
use std::sync::Arc;
use sys::Ret;

/// Runtime policies and implementations are deliberately not part of the
/// offline host declaration.
pub struct Bindings {
    pub target: vmwire::catalog::HostInterface,
    pub expected: vmwire::catalog::HostVersion,
    pub policies: &'static [hvm::hosts::HostSpec],
    pub resolve: fn(u16) -> Option<hvm::ActionCall>,
    pub diagnostic: fn(u16) -> Option<hvm::ActionCall>,
}

pub(crate) enum Hosts {
    Chain,
    Diagnostic,
    Sandbox(&'static str),
}

/// Only malformed ACTION bodies include the error class in tool output.
#[cfg(feature = "mainnet")]
pub(crate) fn host_decode_error(kind: u16, mut error: sys::Error) -> sys::Error {
    if kind >> 8 == Bytecode::ACTION as u16 && error.is(sys::codes::INVALID_FORMAT) {
        error.msg.insert_str(0, "[normal] ");
    }
    error
}

pub(crate) fn bind(
    params: &ParamTable,
    limits: [u8; 3],
    bindings: &Bindings,
    policy: chain_policy::ChainPolicy,
    hosts: Hosts,
) -> Ret<Arc<HvmConfig>> {
    let protocol = params.get_shared::<protocol::params::ProtocolParams>()?;
    let [compute, resource, storage] = limits.map(|limit| protocol.decode_gas_budget(limit));
    let cap = SpaceCap::new(0);
    let gas = GasExtra::new(0, compute, resource, storage);
    let table = GasTable::new(0);
    let target = bindings.target.require(bindings.expected)?;
    let host_fn = match hosts {
        Hosts::Chain => bindings.resolve,
        Hosts::Diagnostic => bindings.diagnostic,
        Hosts::Sandbox(name) => {
            return HvmConfig::bind(
                cap,
                gas,
                table,
                hvm::HostTable::sandbox_for(name, target),
                hvm::Builtin,
                params,
                policy,
            );
        }
    };
    let bridge =
        hvm::HostTable::bind_interface(target, bindings.expected, bindings.policies, host_fn)?;
    HvmConfig::bind(cap, gas, table, bridge, hvm::Builtin, params, policy)
}
