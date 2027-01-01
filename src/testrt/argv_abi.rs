//! Pack and unpack values at the maincall and view boundaries.

use crate::vm::ir as vir;
use crate::vm::{Bytecode, FitIR, Value, ValueTy};
use sys::{Ret, errf};

/// Unpack a hook/maincall argv Value into a flat argument list
/// (Nil → `[]`, single → `[v]`, Tuple → elements).
pub fn unpack_argv(param: Value) -> Vec<Value> {
    match param {
        Value::Nil => Vec::new(),
        Value::Tuple(t) => t.to_vec(),
        other => vec![other],
    }
}

/// A PACK tail and its count belong to the same expression as the values
/// they consume. A nested collection contributes exactly one such value.
fn packed(mut items: Vec<Box<FitIR>>, op: Bytecode) -> Ret<Box<FitIR>> {
    items.push(vir::push_num(items.len() as u128));
    items.push(vir::push_inst(op));
    Ok(vir::IRNodeArray::from_vec(items, Bytecode::IRLISTR)?.try_boxed()?)
}

/// Build one literal expression. Integer literals use their natural width.
/// Use `push_argument` at an ABI boundary to preserve the runtime type.
pub fn value_ir_nodes(v: &Value, out: &mut Vec<Box<FitIR>>) -> Ret<()> {
    match v {
        Value::Nil => out.push(vir::push_nil()),
        Value::Bool(b) => out.push(vir::push_inst(if *b {
            Bytecode::PTRUE
        } else {
            Bytecode::PFALSE
        })),
        Value::U8(n) => out.push(vir::push_num(*n as u128)),
        Value::U16(n) => out.push(vir::push_num(*n as u128)),
        Value::U32(n) => out.push(vir::push_num(*n as u128)),
        Value::U64(n) => out.push(vir::push_num(*n as u128)),
        Value::U128(n) => out.push(vir::push_num(*n)),
        Value::Bytes(b) => out.push(vir::push_bytes(b)?),
        Value::Address(a) => out.push(vir::push_addr(*a)),
        Value::Tuple(t) => {
            let mut items = Vec::with_capacity(t.len() + 2);
            for item in t.as_slice() {
                push_argument(item, None, &mut items)?;
            }
            out.push(packed(items, Bytecode::PACKTUPLE)?);
        }
        Value::Compo(c) if c.is_list() => {
            let list = c.with_list(|items| Ok(items.clone()))?;
            if list.is_empty() {
                out.push(vir::push_inst(Bytecode::NEWLIST));
            } else {
                let mut items = Vec::with_capacity(list.len() + 2);
                for item in list.iter() {
                    push_argument(item, None, &mut items)?;
                }
                out.push(packed(items, Bytecode::PACKLIST)?);
            }
        }
        Value::Compo(c) if c.is_map() => {
            let map = c.with_map(|items| Ok(items.clone()))?;
            if map.is_empty() {
                out.push(vir::push_inst(Bytecode::NEWMAP));
            } else {
                let mut items = Vec::with_capacity(map.len() * 2 + 2);
                for (k, val) in map.iter() {
                    items.push(vir::push_bytes(k)?);
                    push_argument(val, None, &mut items)?;
                }
                out.push(packed(items, Bytecode::PACKMAP)?);
            }
        }
        Value::Handle(..) => {
            return Err(errf!("cannot burn a handle value into a maincall payload"));
        }
        Value::Compo(_) => return Err(errf!("cannot burn a non-list compo value")),
    }
    Ok(())
}

fn push_argument(v: &Value, declared: Option<ValueTy>, out: &mut Vec<Box<FitIR>>) -> Ret<()> {
    use ValueTy::*;
    value_ir_nodes(v, out)?;
    // Preserve a maincall's declared cast. Without a declaration the width
    // of the original value is still observable via CBYTES.
    let ty = match (declared, v) {
        (Some(ty), _) => ty,
        (None, Value::U16(n)) if u8::try_from(*n).is_ok() => U16,
        (None, Value::U32(n)) if u16::try_from(*n).is_ok() => U32,
        (None, Value::U64(n)) if u32::try_from(*n).is_ok() => U64,
        (None, Value::U128(n)) if u64::try_from(*n).is_ok() => U128,
        _ => return Ok(()),
    };
    let last = out.pop().expect("one literal per argument");
    let casted = match ty {
        U8 => vir::push_single(Bytecode::CU8, last),
        U16 => vir::push_single(Bytecode::CU16, last),
        U32 => vir::push_single(Bytecode::CU32, last),
        U64 => vir::push_single(Bytecode::CU64, last),
        U128 => vir::push_single(Bytecode::CU128, last),
        Bytes => vir::push_single(Bytecode::CBYTES, last),
        Address => vir::push_single_p1(Bytecode::CTO, crate::vm::ValueTy::Address as u8, last),
        _ => last,
    };
    out.push(casted);
    Ok(())
}

pub fn codegen_nodes(nodes: &[Box<FitIR>]) -> Ret<Vec<u8>> {
    let mut buf = Vec::new();
    for n in nodes {
        buf.extend(vir::codegen(&vir::lower(n)?)?);
    }
    Ok(buf)
}

/// Emit the argv prefix shared by maincall and view. Only maincall has
/// declared parameter widths to apply before packing.
pub fn burn_prologue(args: &[Value], params: &[(String, ValueTy)]) -> Ret<Vec<u8>> {
    let mut nodes = Vec::with_capacity(args.len() + 2);
    for (i, a) in args.iter().enumerate() {
        push_argument(a, params.get(i).map(|(_, ty)| *ty), &mut nodes)?;
    }
    match args.len() {
        0 => nodes.push(vir::push_nil()),
        1 => {}
        _ => nodes = vec![packed(nodes, Bytecode::PACKTUPLE)?],
    }
    codegen_nodes(&nodes)
}
