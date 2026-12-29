#![forbid(unsafe_code)]
//! fitshc build orchestration: `.fitsh` source + rust kernels (`<name>.rs`
//! files or native fitsh kernel bodies) → compiled contract with verified,
//! injected calc containers.
//!
//! `fitsh_compiler::fitshc` stays a pure
//! library (tokenizer/parser, `collect_calc_requests`,
//! `compile_with_rv64im`); this crate owns everything that touches the file
//! system or spawns processes (kernel discovery, `// fitshc:` metadata,
//! wrapper-crate generation, cargo/rustc, packing, verification).
//! The shared kernel cache is bypassed for burn and verify.

#[cfg(feature = "build")]
pub use fitsh_compiler::lang;
#[cfg(feature = "build")]
pub mod rv64;

#[cfg(feature = "build")]
mod orchestration;
#[cfg(feature = "build")]
pub use orchestration::*;

#[cfg(feature = "simulation")]
mod params_digest;
#[cfg(feature = "build")]
pub mod vm;
#[cfg(feature = "simulation")]
pub use params_digest::params_digest;

#[cfg(feature = "build")]
pub mod amount_lit;
#[cfg(feature = "simulation")]
pub mod burn_gates;
#[cfg(feature = "build")]
pub mod burn_wire;
#[cfg(feature = "simulation")]
pub mod callplan;
#[cfg(any(feature = "deploy", feature = "simulation"))]
mod contract_actions;
#[cfg(feature = "deploy")]
pub mod deploy;
#[cfg(feature = "simulation")]
pub mod driver;
#[cfg(feature = "build")]
pub mod fitshcfg;
#[cfg(feature = "build")]
pub mod include;
#[cfg(feature = "build")]
pub mod inspect;
#[cfg(feature = "simulation")]
pub mod junit;
#[cfg(feature = "build")]
pub mod lockfile;
#[cfg(feature = "simulation")]
pub mod lockscript;
#[cfg(feature = "build")]
pub mod lockscript_manifest;
#[cfg(feature = "build")]
pub mod meta;
#[cfg(feature = "simulation")]
pub mod plan;
#[cfg(feature = "build")]
pub mod publish;
#[cfg(feature = "build")]
pub mod recipe;
#[cfg(feature = "build")]
pub mod repro;
#[cfg(feature = "build")]
pub mod resolve;
#[cfg(feature = "simulation")]
pub mod runner;
#[cfg(feature = "build")]
pub mod rustbuild;
#[cfg(feature = "simulation")]
pub mod simexec;
#[cfg(feature = "simulation")]
pub mod testrt;
#[cfg(feature = "simulation")]
pub mod testrt_front;
#[cfg(feature = "build")]
pub mod teststate;
#[cfg(feature = "build")]
pub mod tools;
#[cfg(feature = "simulation")]
pub mod txbuild;
#[cfg(feature = "build")]
pub mod witness;
