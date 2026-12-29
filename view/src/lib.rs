//! Offline HVM code inspection, shared by the SDK and the FitSH toolchain.
//! The source printer accepts compiler extensions through a type parameter.
#![forbid(unsafe_code)]

macro_rules! fail {
    ($($args:tt)*) => { Err(sys::errf!($($args)*)) };
}
macro_rules! maybe {
    ($cond:expr, $yes:expr, $no:expr) => {
        if $cond { $yes } else { $no }
    };
}

pub mod lang;
pub mod rt;
pub use lang::{PrintExtension, SourceMap};
use vmwire::rt::{ir, value};
