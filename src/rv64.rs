//! RV64 native lowering and execution, re-exported for the command-line tools.
#[cfg(feature = "simulation")]
pub use ::rv64::{CalcFnObj, CalcHostConfig};
pub use fitsh_compiler::ir::rv64::*;
