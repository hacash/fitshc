//! In-memory FitSH simulation using production protocol execution.
#[path = "../../../shared/posjson.rs"]
pub mod posjson;
mod sandbox;
mod setup;
pub mod simchain;
pub use sandbox::{FaultLayer, Sandbox, ViewLayer};
