//! FitSH extends the wire tree with source-language operations. Only the
//! closed form obtained by lowering can cross the codegen boundary.
use crate::rt::Bytecode;
pub use hvm_codegen::{
    codegen, convert_ir_to_bytecode, convert_ir_to_runtime_bytecode, runtime_irs_to_exec_bytecodes,
};
use vmwire::rt::ir as wire;
pub use wire::{
    IR, IRExtension, IRNodeBytecodes, IRNodeLeaf, IRNodeParam1, IRNodeParam2, IRNodeParams, IRView,
    VmIR, build_param1_multi_node, drop_irblock_wrap, param1_multi_parts, parse_ir_block,
    parse_ir_list, parse_ir_node_one, push_double_box, push_quad_box, push_single, push_single_p1,
    push_user_invoke, push_user_splice,
};

#[macro_use]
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

/// In-memory FitSH expression or statement. Use [`lower`] for a single node
/// or [`lower_body`] for a function before encoding or emitting HVM code.
///
/// ```
/// use fitsh_compiler::ir::*;
/// let fit: Box<FitIR> = push_num(42);
/// let vm = lower(&fit).unwrap();
/// let encoded = vm.serialize().unwrap();
/// let decoded = parse_ir_node_one(&encoded, &mut 0).unwrap();
/// assert_eq!(codegen(&vm).unwrap(), codegen(&decoded).unwrap());
/// ```
///
/// ```compile_fail,E0599
/// use fitsh_compiler::ir::*;
/// push_num(42).serialize().unwrap();
/// ```
///
/// ```compile_fail,E0599
/// use fitsh_compiler::ir::*;
/// IRNodeArray::new_block().codegen().unwrap();
/// ```
///
/// Local, item and field updates accept only the four arithmetic operations
/// represented by `LxOp`. A stack instruction cannot be an update operator.
///
/// ```compile_fail,E0308
/// use fitsh_compiler::ir::{self, LocalUpdate};
/// use fitsh_compiler::rt::Bytecode;
/// let invalid = LocalUpdate {
///     slot: 63,
///     op: Bytecode::POP,
///     value: ir::push_num(7),
/// };
/// ```
pub type FitIR = IR<FitExt>;
macro_rules! fit_shapes {
    ($($shape:ident),*) => {$(pub type $shape = wire::$shape<FitExt>;)*}
}
// Pin the extension type for builders that take no child operands.
macro_rules! constructors {
    ($($name:ident($($arg:ident: $ty:ty),*);)*) => {$(
        pub fn $name($($arg:$ty),*) -> Box<FitIR> { wire::$name($($arg),*) }
    )*}
}

macro_rules! aliases {
    () => {
        fit_shapes!(
            IRNodeArray,
            IRNodeDouble,
            IRNodeSingle,
            IRNodeTriple,
            IRNodeQuad,
            IRNodeQuint,
            IRNodeParam1Single,
            IRNodeParam2Single
        );

        pub fn boxed(payload: impl Into<FitIR>) -> Box<FitIR> {
            FitIR::boxed_from(payload)
        }

        constructors! {
            push_nil();
            push_inst(op: Bytecode);
            push_double(op: Bytecode, x: Bytecode, y: Bytecode);
            push_local_get(slot: u8, text: String);
            push_num(n: u128);
            push_addr(addr: field::Address);
        }
        pub fn push_bytes(b: &[u8]) -> sys::Ret<Box<FitIR>> {
            wire::push_bytes(b)
        }
    };
}
aliases!();
fit_shapes!(
    IRNodeParam1Double,
    IRNodeParam1Quad,
    IRNodeParam1Triple,
    IRNodeParamsSingle
);
pub type Param1MultiParts<'a> = wire::Param1MultiParts<'a, FitExt>;

#[cfg(feature = "syntax")]
pub(crate) mod draft;
#[cfg(feature = "syntax")]
mod finalize;
#[cfg(feature = "syntax")]
pub(crate) use finalize::finalize_body;

#[cfg(feature = "compiler")]
pub mod rv64;
