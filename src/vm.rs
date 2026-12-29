//! Compiler vocabulary and runtime helpers used by FitSH command drivers.
#[cfg(feature = "simulation")]
pub use ::rv64 as calc;
pub use fitsh_compiler::*;
#[cfg(feature = "simulation")]
pub use hvm::{diag, state::is_contract_state_key};
#[cfg(not(feature = "simulation"))]
pub use vmwire::rt::calc;

pub mod action {
    pub use fitsh_compiler::action::*;
    #[cfg(feature = "simulation")]
    pub use hvm::contract::contract_deploy_charge_bytes;
    #[cfg(feature = "simulation")]
    pub use vmwire::contract::*;
}
