//! FitSH source types, assembly and metadata layered over the shared VM formats.
use Bytecode::*;
use field::*;
use sys::{Error, Rerr, Ret};
pub use vmwire::bytecode_intro_sig;
use vmwire::catalog::HostInterface;
pub use vmwire::rt::callsite::*;
pub use vmwire::rt::cap::*;
pub use vmwire::rt::verify::*;
pub use vmwire::rt::xop::*;
pub use vmwire::rt::*;

pub const IR_NAME_DIV: &str = "div";
pub const IR_NAME_MUL_DIV: &str = "mul_div";

mod bytecode_class;
pub use bytecode_class::*;

include!("lang.rs");
include!("action_defs.rs");
include!("asm_lex.rs");
include!("asm_decode.rs");
include!("asm_pretty.rs");
include!("asm.rs");
include!("sourcemap.rs");

pub fn local_operand_param_parse(mark: u8) -> (String, u8) {
    let (op, idx) = decode_local_operand_mark(mark);
    (op.symbol().to_owned(), idx)
}

pub fn local_logic_param_parse(mark: u8) -> (String, u8) {
    let (op, idx) = decode_local_logic_mark(mark);
    (op.symbol().to_owned(), idx)
}

pub fn fin_source_call_spec(id: &str) -> VmrtRes<Option<FinSpec>> {
    Ok(fin_specs().iter().copied().find(|spec| spec.name == id))
}

pub fn ascii_show_string(bytes: &[u8]) -> Option<String> {
    bytes
        .iter()
        .all(|b| *b == b'\n' || (32..=126).contains(b))
        .then(|| String::from_utf8(bytes.to_vec()).expect("ASCII"))
}
pub fn is_user_call_inst(op: Bytecode) -> bool {
    op.is_user_call_inst()
}
