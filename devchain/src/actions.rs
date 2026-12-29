//! The shared protocol actions.

protocol::compose_actions! {
    groups: [
        protocol::action_sets::Transfers,
        protocol::action_sets::Guards,
        vmwire::action_sets::EnvFuncs,
        protocol::action_sets::Tex,
        protocol::action_sets::Ast,
        vmwire::action_sets::Contracts,
        protocol::mainnet::action_sets::MainnetInscriptions,
    ],
    bind: hvm::bind_actions,
    tx_ext: hvm::HvmTx,
    host_decode_error: crate::execution::host_decode_error,
    enum: ChainAction,
    exec_params: protocol::exec::exec_params,
}

#[cfg(feature = "execute")]
const _: () = hvm::hosts::assert_hosts(ChainAction::HOST_ACTIONS);
