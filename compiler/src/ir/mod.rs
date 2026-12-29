//! FitSH extends the wire tree with source-language operations. Only the
//! closed form obtained by lowering can cross the codegen boundary.
use crate::rt::Bytecode;
pub use hvm_codegen::{
    convert_ir_to_bytecode, convert_ir_to_runtime_bytecode, runtime_irs_to_exec_bytecodes,
};
use vmwire::rt::ir as wire;
pub use wire::{
    IR, IRExtension, IRNodeBytecodes, IRNodeEmpty, IRNodeLeaf, IRNodeParam1, IRNodeParam2,
    IRNodeParams, VmIR, build_param1_multi_node, drop_irblock_wrap, param1_multi_parts,
    parse_ir_block, parse_ir_list, parse_ir_node_one, push_double_box, push_quad_box, push_single,
    push_single_noret, push_single_p1, push_single_p1_hr, push_user_invoke, push_user_splice,
};

mod extension;
mod typed;
pub use typed::*;
mod lower;
mod relocation;
pub mod struct_schema;
pub use extension::*;
pub use lower::*;
pub use relocation::*;
pub use struct_schema::{
    ContainerElemShape, ContainerElemTy, ContainerTypeShape, FlatLeaf, L1Ty, NestedField,
    PathTarget, StructField, StructFieldTy, StructLayout, StructRefShape, StructSchema,
    TypeRelation, VarField,
};

pub type FitIR = IR<FitExt>;
macro_rules! fit_shapes {
    ($($shape:ident),*) => {$(pub type $shape = wire::$shape<FitExt>;)*}
}
fit_shapes!(
    IRNodeArray,
    IRNodeDouble,
    IRNodeSingle,
    IRNodeTriple,
    IRNodeQuad,
    IRNodeQuint,
    IRNodeParam1Double,
    IRNodeParam1Quad,
    IRNodeParam1Single,
    IRNodeParam1Triple,
    IRNodeParam2Single,
    IRNodeParamsSingle
);
pub type Param1MultiParts<'a> = wire::Param1MultiParts<'a, FitExt>;

pub fn boxed(payload: impl Into<FitIR>) -> Box<FitIR> {
    FitIR::boxed_from(payload)
}

// Pin the extension type for builders that take no child operands.
macro_rules! constructors {
    ($($name:ident($($arg:ident: $ty:ty),*);)*) => {$(
        pub fn $name($($arg:$ty),*) -> Box<FitIR> { wire::$name($($arg),*) }
    )*}
}
constructors! {
    push_empty();
    push_nil();
    push_inst(op: Bytecode);
    push_inst_noret(op: Bytecode);
    push_double(op: Bytecode, x: Bytecode, y: Bytecode);
    push_local_get(slot: u8, text: String);
    push_num(n: u128);
    push_addr(addr: field::Address);
}
pub fn push_bytes(b: &[u8]) -> sys::Ret<Box<FitIR>> {
    wire::push_bytes(b)
}
pub fn push_const_ref(node: Box<FitIR>, name: std::sync::Arc<str>) -> Box<FitIR> {
    boxed(IRNodeConstRef {
        node,
        name,
        span: None,
    })
}

#[cfg(feature = "compiler")]
pub mod rv64;
