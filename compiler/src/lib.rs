//! FitSH contract compilation, syntax analysis and IR lowering.
#![forbid(unsafe_code)]

macro_rules! fail {
    (reason = $reason:expr, $($args:tt)*) => {
        Err(sys::errf!($($args)*).with_value(std::sync::Arc::new($reason)))
    };
    ($($args:tt)*) => { Err(sys::errf!($($args)*)) };
}
#[cfg(feature = "syntax")]
macro_rules! maybe {
    ($cond:expr, $yes:expr, $no:expr) => {
        if $cond { $yes } else { $no }
    };
}
#[cfg(feature = "syntax")]
macro_rules! s {
    ("") => {
        String::new()
    };
    ($v:expr) => {
        ($v).to_string()
    };
}

#[cfg(feature = "syntax")]
macro_rules! never {
    () => {
        unreachable!()
    };
}
#[cfg(feature = "compiler")]
pub mod action;
#[cfg(feature = "compiler")]
pub mod contract;
#[cfg(feature = "compiler")]
pub mod fitshc;
pub mod ir;
pub mod lang;
pub mod rt;

pub use hvm_codegen::{
    convert_ir_to_bytecode, convert_ir_to_runtime_bytecode, runtime_irs_to_exec_bytecodes,
};
pub use ir::{FitExt, FitIR, FitOps, IR, IRNodeArray, VmIR};
pub use lang::SourceMap;
pub use rt::{
    ACTION_DEFS, ACTION_ENV_DEFS, ACTION_VIEW_DEFS, DecodedInst, KwTy, OpTy, Token, TokenSpan,
    decode_bytecode, is_burnable_jump,
};
pub use vmwire::rt::*;
pub use vmwire::{
    HostCatalog, HostCatalogBuilder, HostRowDesc, catalog, itr_err_code, itr_err_fmt,
};
