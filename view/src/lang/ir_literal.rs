// Shared literal inference and recovery for parser (`Syntax`) and decompiler (`Formater`).

use crate::rt::Bytecode::*;
use crate::value::{Value, ValueTy};

/// Static type of an IR subtree when it is a literal or an explicit cast wrapper.
/// Only the parser (`const_literal.rs`) needs it; the decompiler infers types
/// from the encoded instruction itself.
pub fn ir_node_effective_ty<X>(node: &IR<X>) -> Option<ValueTy> {
    if let Some(ty) = ir_literal_ty(node) {
        return Some(ty);
    }
    if let Some(single) = node.as_single() {
        return match single.inst {
            CU8 => Some(ValueTy::U8),
            CU16 => Some(ValueTy::U16),
            CU32 => Some(ValueTy::U32),
            CU64 => Some(ValueTy::U64),
            CU128 => Some(ValueTy::U128),
            CBYTES => Some(ValueTy::Bytes),
            _ => None,
        };
    }
    if let Some(single) = node.as_param1_single()
        && single.inst == CTO
    {
        return ValueTy::build(single.para).ok();
    }
    None
}

/// Literal / leaf-opcode type used by `ir_node_effective_ty`.
pub fn ir_literal_ty<X>(node: &IR<X>) -> Option<ValueTy> {
    if let Some(leaf) = node.as_leaf() {
        return match leaf.inst {
            P0 | P1 | P2 | P3 => Some(ValueTy::U8),
            PTRUE | PFALSE => Some(ValueTy::Bool),
            PNBUF => Some(ValueTy::Bytes),
            _ => None,
        };
    }
    if let Some(param1) = node.as_param1()
        && param1.inst == PU8
    {
        return Some(ValueTy::U8);
    }
    if let Some(param2) = node.as_param2()
        && param2.inst == PU16
    {
        return Some(ValueTy::U16);
    }
    if let Some(params) = node.as_params() {
        return match params.inst {
            PBUF | PBUFL => Some(ValueTy::Bytes),
            _ => None,
        };
    }
    if let Some(single) = node.as_single() {
        return match single.inst {
            CU8 => Some(ValueTy::U8),
            CU16 => Some(ValueTy::U16),
            CU32 => Some(ValueTy::U32),
            CU64 => Some(ValueTy::U64),
            CU128 => Some(ValueTy::U128),
            CBYTES => Some(ValueTy::Bytes),
            _ => None,
        };
    }
    if let Some(single) = node.as_param1_single()
        && single.inst == CTO
    {
        return ValueTy::build(single.para).ok();
    }
    None
}

pub fn ir_literal_value<X>(node: &IR<X>, policy: &chain_policy::ChainPolicy) -> Ret<Option<Value>> {
    if let Some(leaf) = node.as_leaf() {
        return Ok(Some(match leaf.inst {
            P0 => Value::U8(0),
            P1 => Value::U8(1),
            P2 => Value::U8(2),
            P3 => Value::U8(3),
            PNIL => Value::Nil,
            PTRUE => Value::Bool(true),
            PFALSE => Value::Bool(false),
            PNBUF => Value::Bytes(vec![]),
            _ => return Ok(None),
        }));
    }
    if let Some(param1) = node.as_param1() {
        return Ok(maybe!(
            param1.inst == PU8,
            Some(Value::U8(param1.para)),
            None
        ));
    }
    if let Some(param2) = node.as_param2() {
        return Ok(maybe!(
            param2.inst == PU16,
            Some(Value::U16(u16::from_be_bytes(param2.para))),
            None
        ));
    }
    if let Some(params) = node.as_params() {
        return Ok(decode_pbuf_payload(params).map(Value::Bytes));
    }
    if let Some(single) = node.as_single() {
        let Some(mut value) = ir_literal_value(&*single.subx, policy)? else {
            return Ok(None);
        };
        let cast = match single.inst {
            CU8 => value.cast_width(8),
            CU16 => value.cast_width(16),
            CU32 => value.cast_width(32),
            CU64 => value.cast_width(64),
            CU128 => value.cast_width(128),
            CBYTES => value.cast_bytes(),
            _ => return Ok(None),
        };
        if cast.is_err() {
            return Ok(None);
        }
        return Ok(Some(value));
    }
    if let Some(single) = node.as_param1_single() {
        if single.inst != CTO {
            return Ok(None);
        }
        let Some(mut value) = ir_literal_value(&*single.subx, policy)? else {
            return Ok(None);
        };
        if value.cast_to(single.para, policy).is_err() {
            return Ok(None);
        }
        return Ok(Some(value));
    }
    Ok(None)
}

#[derive(Clone)]
pub struct IrRecoveredLiteral {
    pub text: String,
    pub ty: Option<ValueTy>,
}

impl IrRecoveredLiteral {
    fn numeric(text: String, ty: ValueTy) -> Self {
        Self { text, ty: Some(ty) }
    }

    fn text_lit(text: String) -> Self {
        Self {
            text,
            ty: Some(ValueTy::Bytes),
        }
    }

    fn addr(text: String) -> Self {
        Self {
            text,
            ty: Some(ValueTy::Address),
        }
    }
}

pub fn escape_lang_string_literal(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('\t', "\\t")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('"', "\\\"")
}

pub fn ascii_decode_show_string(data: &[u8]) -> Option<String> {
    if data.is_empty() {
        return Some(String::new());
    }
    if data
        .iter()
        .all(|&b| (0x20..=0x7E).contains(&b) || b == 0x0a || b == 0x0d || b == 0x09)
    {
        std::str::from_utf8(data).ok().map(|s| s.to_string())
    } else {
        None
    }
}

pub fn ir_recover_quoted_bytes_literal(data: &[u8]) -> Option<String> {
    let raw = ascii_decode_show_string(data)?;
    Some(format!("\"{}\"", escape_lang_string_literal(&raw)))
}

/// Sole conversion from scalar/container literals to decompiler text (`IrRecoveredLiteral`).
/// All recovery paths must end here after constructing a suitable [`Value`].
fn ir_recovered_literal_from_value(v: Value) -> Option<IrRecoveredLiteral> {
    use Value::*;
    match v {
        // Historical `literal_from_node` did not recover PNIL / empty bytes leaves.
        Nil => None,
        Bool(b) => Some(IrRecoveredLiteral::numeric(
            if b { "true" } else { "false" }.to_string(),
            ValueTy::Bool,
        )),
        U8(n) => Some(IrRecoveredLiteral::numeric(n.to_string(), ValueTy::U8)),
        U16(n) => Some(IrRecoveredLiteral::numeric(n.to_string(), ValueTy::U16)),
        U32(n) => Some(IrRecoveredLiteral::numeric(n.to_string(), ValueTy::U32)),
        U64(n) => Some(IrRecoveredLiteral::numeric(n.to_string(), ValueTy::U64)),
        U128(n) => Some(IrRecoveredLiteral::numeric(n.to_string(), ValueTy::U128)),
        Bytes(bs) => {
            if bs.is_empty() {
                return None;
            }
            let text = ir_recover_quoted_bytes_literal(&bs)?;
            Some(IrRecoveredLiteral::text_lit(text))
        }
        Address(a) => Some(IrRecoveredLiteral::addr(a.to_readable())),
        _ => None,
    }
}

fn decode_be_uint_payload_u128(data: &[u8]) -> Option<u128> {
    if data.len() > 16 {
        return None;
    }
    let mut value = 0u128;
    for &b in data {
        value = (value << 8) | b as u128;
    }
    Some(value)
}

fn u128_to_scalar_value(n: u128, ty: ValueTy) -> Option<Value> {
    use ValueTy::*;
    match ty {
        U8 => u8::try_from(n).ok().map(Value::U8),
        U16 => u16::try_from(n).ok().map(Value::U16),
        U32 => u32::try_from(n).ok().map(Value::U32),
        U64 => u64::try_from(n).ok().map(Value::U64),
        U128 => Some(Value::U128(n)),
        _ => None,
    }
}

/// Operand IR for `CU8`…`CU128` without applying the outer cast (matches legacy `numeric_literal_from`).
/// Integer PBUF payloads are narrowed to `cast_target` width so `Value::ty` matches the cast for recovery.
fn ir_cast_operand_recovery_value<X>(inner: &IR<X>, cast_target: ValueTy) -> Option<Value> {
    if let Some(leaf) = inner.as_leaf() {
        match leaf.inst {
            P0 => return Some(Value::U8(0)),
            P1 => return Some(Value::U8(1)),
            P2 => return Some(Value::U8(2)),
            P3 => return Some(Value::U8(3)),
            PTRUE => return Some(Value::Bool(true)),
            PFALSE => return Some(Value::Bool(false)),
            _ => {}
        }
    }
    if let Some(param1) = inner.as_param1()
        && param1.inst == PU8
    {
        return Some(Value::U8(param1.para));
    }
    if let Some(param2) = inner.as_param2()
        && param2.inst == PU16
    {
        return Some(Value::U16(u16::from_be_bytes(param2.para)));
    }
    if let Some(params) = inner.as_params()
        && params.inst == PBUF
    {
        let data = decode_pbuf_params_borrow(params)?;
        // Only the shortest big-endian form emitted by push_num is a
        // numeric literal. Preserve explicit byte casts, including leading
        // zeroes and values that would recompile to P0..3, PU8 or PU16.
        if data.first() == Some(&0)
            || !matches!(
                (data.len(), cast_target),
                (3..=4, ValueTy::U32) | (5..=8, ValueTy::U64) | (9..=16, ValueTy::U128)
            )
        {
            return None;
        }
        let n = decode_be_uint_payload_u128(data)?;
        return u128_to_scalar_value(n, cast_target);
    }
    None
}

pub fn ir_recovered_literal<X>(
    node: &IR<X>,
    policy: &chain_policy::ChainPolicy,
) -> Option<IrRecoveredLiteral> {
    use crate::rt::Bytecode::*;

    if let Some(single) = node.as_single() {
        let cast_target = match single.inst {
            CU8 => Some(ValueTy::U8),
            CU16 => Some(ValueTy::U16),
            CU32 => Some(ValueTy::U32),
            CU64 => Some(ValueTy::U64),
            CU128 => Some(ValueTy::U128),
            _ => None,
        };
        if let Some(ct) = cast_target {
            let v = ir_cast_operand_recovery_value(&*single.subx, ct)?;
            if v.ty() != ct {
                return None;
            }
            return ir_recovered_literal_from_value(v);
        }
        // In particular, CBYTES of a printable number is still an
        // operation. Replacing it by the resulting string loses the cast.
        return None;
    }
    if let Some(cast) = node.as_param1_single()
        && !(cast.inst == CTO
            && cast.para == ValueTy::Address as u8
            && cast.subx.opcode() == Some(PBUF))
    {
        // Only the canonical address constructor is literal syntax.
        // A conversion to bool must survive even for a known operand.
        return None;
    }

    let v = ir_literal_value(node, policy).ok()??;
    ir_recovered_literal_from_value(v)
}
