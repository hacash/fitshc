//! struct schema: declaration-time model, resolved byte layout, and the L1
//! inferred-type sideband (plan FITSH-HALF-TYPE §8.2/§8.3 D-S1/D-S7/D-S8,
//! §3.1, §3.5).
//!
//! A `struct` declaration is compile-time-only (S1: zero artifact bytes).
//! The schema turns the declared field list into a static byte layout:
//!
//! - **fixed width**: every field is a fixed-size scalar or a nested
//!   fixed-width struct; fields flatten to declaration-order BE concatenation
//!   (S8: nested fields occupy their sub-struct's width at a static offset).
//! - **variable (varlen)**: one or more direct `bytes` fields; every fixed
//!   field keeps a static offset (fixed fields concatenate first, V1), each
//!   `bytes` field is framed as `len8 ++ data` in declaration order
//!   (D-S18: single-byte length prefix, ≤255, runtime-checked by the frame's
//!   own `CU8` guard).
//!
//! Nesting law (D-S7): fixed-nests-fixed flattens; a struct with a direct
//! `bytes` field is varlen and may NOT be nested anywhere (v1 forbids
//! varlen-nesting); `ref Struct`, container and recursive fields are compile
//! errors (enforced at resolution, see [`self::resolve_struct`]).
//!
//! Because recursion is forbidden, the resolved schema graph is a tree: a
//! nested field carries its inner `Rc<StructSchema>` directly.

use crate::rt::ValueTy;

use std::rc::Rc;

mod inferred;
mod resolve;

pub use inferred::{
    ContainerElemShape, ContainerElemTy, ContainerTypeShape, L1Ty, StructRefShape, TypeRelation,
};
pub use resolve::{resolve_struct, resolve_struct_group, resolve_struct_group_with_warnings};

/// A field's declared type: a scalar or a nested value-form struct name.
/// (Plan D-S7: `ref Struct`, `list`/`map`/`tuple` fields are rejected at
/// resolution; the reference form never nests.)
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructFieldTy {
    Scalar(ValueTy),
    Nested(String),
}

impl StructFieldTy {
    pub fn scalar(&self) -> Option<ValueTy> {
        match self {
            StructFieldTy::Scalar(t) => Some(*t),
            StructFieldTy::Nested(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructField {
    pub name: String,
    pub ty: StructFieldTy,
}

/// Schema-period field-count gate (CHANGES C10/D14-a): both construct forms
/// (value and `ref`) lower the field list to one packed component
/// (`PACKLIST`), and the interpreter caps a packed component at
/// `SpaceCap::compo_length` items (`vm/src/rt/cap.rs`, default 128), faulting
/// `OutOfCompoLen` beyond it. The gate therefore only rejects programs that
/// would already die at runtime. It also keeps every reference-form field
/// slot index within `u8` (`FieldBaseKind::RefItem`), closing the `idx as u8`
/// silent-truncation face at `expr.rs`.
pub const MAX_STRUCT_FIELDS: usize = 128;

/// Value-form width envelope (CHANGES C1/D2-a static half): a fixed-width
/// total length and every field offset must stay within one u8. Both are
/// compile-time constants, so an oversized fixed layout is rejected here at
/// the schema instead of being left as a runtime trap. A variable-length
/// (`bytes`) total is dynamic and stays with the runtime assembly guard
/// (D3-a); only its fixed head is known here.
pub const MAX_VALUE_WIDTH: usize = 255;

/// Fixed byte width of a scalar in the value-form buffer (`extract_bytes`
/// law: canbe.rs — Bool/U8 1, U16 2, U32 4, U64 8, U128 16, Address 21).
pub fn scalar_wire_size(ty: ValueTy) -> Option<usize> {
    Some(match ty {
        ValueTy::Bool | ValueTy::U8 => 1,
        ValueTy::U16 => 2,
        ValueTy::U32 => 4,
        ValueTy::U64 => 8,
        ValueTy::U128 => 16,
        ValueTy::Address => field::Address::SIZE,
        _ => return None,
    })
}

/// A nested fixed-width struct field with its resolved inner schema.
#[derive(Debug, Clone)]
pub struct NestedField {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub schema: Rc<StructSchema>,
}

/// Resolved layout of a value-form struct.
#[derive(Debug, Clone)]
pub enum StructLayout {
    Fixed {
        /// Total buffer width (`SIZE == W` decode assertion).
        size: usize,
        /// Every scalar leaf with its flattened static offset (S8). Nested
        /// struct sub-fields appear under their joined path
        /// (`["b","x"]` for `r.b.x`).
        leaves: Vec<FlatLeaf>,
    },
    Varlen {
        /// Byte width of the fixed head (fixed fields, static offsets; V1:
        /// fixed-width fields concatenate first).
        head: usize,
        /// Fixed scalar leaves (offsets inside the head, nested flattened).
        leaves: Vec<FlatLeaf>,
        /// `bytes` fields in declaration order (framed `len8 ++ data`).
        vars: Vec<VarField>,
    },
}

/// One leaf of the flattened access plan: a scalar field reachable at a
/// static offset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatLeaf {
    /// Field path from the outer struct (`["b","x"]` for `r.b.x`).
    pub path: Vec<String>,
    pub ty: ValueTy,
    pub offset: usize,
    pub size: usize,
}

/// One variable (`bytes`) field of a varlen struct, in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarField {
    pub name: String,
    /// Number of variable fields declared BEFORE this one (the prefix-chain
    /// walk depth needed to reach its dynamic offset).
    pub var_index: usize,
}

/// A resolved value-form struct declaration.
#[derive(Debug, Clone)]
pub struct StructSchema {
    pub name: String,
    pub fields: Vec<StructField>,
    pub layout: StructLayout,
    /// Direct nested struct fields with their resolved inner schemas
    /// (declaration order).
    pub nested: Vec<NestedField>,
}

/// Result of resolving a dotted field path against a schema.
#[derive(Debug, Clone)]
pub enum PathTarget {
    /// A scalar leaf (static offset, fixed width).
    Leaf(FlatLeaf),
    /// A nested struct field (static offset + its resolved schema).
    Nested(NestedField),
    /// A variable (`bytes`) field of a varlen struct: dynamic offset; the
    /// prefix walk crosses `var_index` variable fields first.
    VarField { var_index: usize },
}

impl StructSchema {
    pub fn is_fixed(&self) -> bool {
        matches!(self.layout, StructLayout::Fixed { .. })
    }

    /// Total fixed width (None for varlen: runtime size is dynamic).
    pub fn fixed_size(&self) -> Option<usize> {
        match &self.layout {
            StructLayout::Fixed { size, .. } => Some(*size),
            StructLayout::Varlen { .. } => None,
        }
    }

    /// 0-based declaration-order index of a direct field (reference form list slot).
    pub fn field_index(&self, name: &str) -> Option<usize> {
        self.fields.iter().position(|f| f.name == name)
    }

    /// Look up a direct nested struct field by name.
    pub fn nested_field(&self, name: &str) -> Option<&NestedField> {
        self.nested.iter().find(|n| n.name == name)
    }

    /// Static lookup of a dotted field path (`b.x`) down to a scalar leaf, a
    /// whole nested struct, or a varlen `bytes` field.
    pub fn lookup_path(&self, path: &[String]) -> Option<PathTarget> {
        let (head, rest) = path.split_first()?;
        // Varlen `bytes` field?
        if let StructLayout::Varlen { vars, .. } = &self.layout {
            if rest.is_empty() {
                if let Some(v) = vars.iter().find(|v| &v.name == head) {
                    return Some(PathTarget::VarField {
                        var_index: v.var_index,
                    });
                }
            }
        }
        // Direct nested struct field?
        if let Some(n) = self.nested.iter().find(|n| &n.name == head) {
            if rest.is_empty() {
                return Some(PathTarget::Nested(n.clone()));
            }
            // Descend into the inner schema and rebase the offset.
            return match n.schema.lookup_path(rest)? {
                PathTarget::Leaf(mut l) => {
                    l.offset += n.offset;
                    let mut full = vec![head.clone()];
                    full.extend(l.path);
                    l.path = full;
                    Some(PathTarget::Leaf(l))
                }
                PathTarget::Nested(mut inner) => {
                    inner.offset += n.offset;
                    Some(PathTarget::Nested(inner))
                }
                PathTarget::VarField { .. } => None, // inner is fixed by law
            };
        }
        // Direct scalar leaf (flattened plan: `path.len() == 1` for direct,
        // longer for nested sub-fields reached without a nested hop).
        let leaves = match &self.layout {
            StructLayout::Fixed { leaves, .. } => leaves,
            StructLayout::Varlen { leaves, .. } => leaves,
        };
        if path.len() == 1 {
            if let Some(l) = leaves
                .iter()
                .find(|l| l.path.len() == 1 && &l.path[0] == head)
            {
                return Some(PathTarget::Leaf(l.clone()));
            }
        }
        None
    }
}
