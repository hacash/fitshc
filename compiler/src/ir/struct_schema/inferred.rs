//! Nominal and inferred types carried alongside compiled expressions.

use super::StructSchema;
use crate::rt::ValueTy;
use std::rc::Rc;

/// Nominal struct shape carried on function signatures / splice descriptors
/// (plan §8.2: value form `Point` vs reference form `ref Point`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StructRefShape {
    Value(String),
    Ref(String),
}

impl StructRefShape {
    pub fn name(&self) -> &str {
        match self {
            StructRefShape::Value(n) | StructRefShape::Ref(n) => n,
        }
    }

    pub fn is_ref(&self) -> bool {
        matches!(self, StructRefShape::Ref(_))
    }

    pub fn to_l1(&self, schema: Rc<StructSchema>) -> L1Ty {
        match self {
            StructRefShape::Value(_) => L1Ty::Struct(schema),
            StructRefShape::Ref(_) => L1Ty::RefStruct(schema),
        }
    }
}

/// Unresolved element/key shape for a flat container annotation in function
/// signatures / pre-scans (plan §3.1/§3.6 D9): scalar or value-form struct
/// name. Resolved to [`ContainerElemTy`] once a scope's struct schema table is
/// available.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContainerElemShape {
    Scalar(ValueTy),
    Struct(String),
}

impl ContainerElemShape {
    pub fn resolve<F>(&self, lookup: &F) -> Option<ContainerElemTy>
    where
        F: Fn(&str) -> Option<Rc<StructSchema>>,
    {
        match self {
            ContainerElemShape::Scalar(vt) => Some(ContainerElemTy::Scalar(*vt)),
            ContainerElemShape::Struct(name) => lookup(name).map(ContainerElemTy::Struct),
        }
    }

    pub fn desc(&self) -> String {
        match self {
            ContainerElemShape::Scalar(vt) => vt.name().to_string(),
            ContainerElemShape::Struct(name) => name.clone(),
        }
    }
}

/// Unresolved flat container type shape carried on function signatures and
/// splice descriptors (`list<T>` / `map<K, V>`, plan §3.6 D9). Wire type stays
/// `ValueTy::Compo`; this sideband carries compile-time-only element/key types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContainerTypeShape {
    List(ContainerElemShape),
    Map(ContainerElemShape, ContainerElemShape),
}

impl ContainerTypeShape {
    pub fn resolve_l1<F>(&self, lookup: F) -> Option<L1Ty>
    where
        F: Fn(&str) -> Option<Rc<StructSchema>>,
    {
        match self {
            ContainerTypeShape::List(elem) => elem.resolve(&lookup).map(L1Ty::List),
            ContainerTypeShape::Map(k, v) => {
                let k = k.resolve(&lookup)?;
                let v = v.resolve(&lookup)?;
                Some(L1Ty::Map(k, v))
            }
        }
    }

    pub fn desc(&self) -> String {
        match self {
            ContainerTypeShape::List(elem) => format!("list<{}>", elem.desc()),
            ContainerTypeShape::Map(k, v) => format!("map<{}, {}>", k.desc(), v.desc()),
        }
    }
}

/// Resolved element or key type of a flat container (`list<T>` / `map<K, V>`,
/// plan §3.1/§3.6 D9): non-Nil scalar or value-form struct.
#[derive(Clone, Debug)]
pub enum ContainerElemTy {
    Scalar(ValueTy),
    Struct(Rc<StructSchema>),
}

impl ContainerElemTy {
    pub fn to_l1(&self) -> L1Ty {
        match self {
            ContainerElemTy::Scalar(vt) => L1Ty::Scalar(*vt),
            ContainerElemTy::Struct(s) => L1Ty::Struct(s.clone()),
        }
    }

    pub fn exact_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (ContainerElemTy::Scalar(a), ContainerElemTy::Scalar(b)) => a == b,
            (ContainerElemTy::Struct(a), ContainerElemTy::Struct(b)) => a.name == b.name,
            _ => false,
        }
    }

    pub fn desc(&self) -> String {
        match self {
            ContainerElemTy::Scalar(t) => t.name().to_string(),
            ContainerElemTy::Struct(s) => s.name.clone(),
        }
    }

    /// Valid scalar element type for `list<T>` and value type for `map<K, V>`
    /// (plan §3.6 D9: all scalars except `Nil`).
    pub fn is_valid_elem_scalar(ty: ValueTy) -> bool {
        matches!(
            ty,
            ValueTy::Bool
                | ValueTy::U8
                | ValueTy::U16
                | ValueTy::U32
                | ValueTy::U64
                | ValueTy::U128
                | ValueTy::Bytes
                | ValueTy::Address
        )
    }

    /// Valid scalar key type for `map<K, V>` (plan §3.6 D9: `U8..U128`,
    /// `Bytes`, `Address` — `Bool`/`Nil` rejected, matching `extract_key_bytes`).
    pub fn is_valid_map_key_scalar(ty: ValueTy) -> bool {
        matches!(
            ty,
            ValueTy::U8
                | ValueTy::U16
                | ValueTy::U32
                | ValueTy::U64
                | ValueTy::U128
                | ValueTy::Bytes
                | ValueTy::Address
        )
    }
}

/// L1 inferred type sideband (plan §2.1/§3.1/§8.6 item 3). Covers scalars,
/// value-form structs (`Struct`), reference-form structs (`RefStruct`), and
/// flat typed containers (`List`/`Map`).
///
/// C2 Unknown/Opaque dichotomy (CHANGES C2, 2026-12-04):
/// - `Unknown` is reserved for **modeled-rule illegal combinations** (e.g.
///   `Point + 1`, cross-cluster operations): the sideband has a rule for the
///   shape and the operands violate it — a hard compile error at pinned /
///   exact positions.
/// - `Opaque` marks **table-unmodeled shapes** (an opcode/IR shape the L1
///   tables do not model). Opaque carries the `Dynamic` treatment everywhere:
///   it passes framed boundaries and draws the directed `as T` hint at
///   pinned/exact positions. Byte-stable: these are exactly the positions
///   `Dynamic` already occupies.
#[derive(Clone, Debug)]
pub enum L1Ty {
    /// A modeled rule violated by its operands (compile error).
    Unknown,
    /// A runtime value of no known static type.
    Dynamic,
    /// A shape the L1 tables do not model (treated exactly like `Dynamic`).
    Opaque,
    Scalar(ValueTy),
    Struct(Rc<StructSchema>),
    RefStruct(Rc<StructSchema>),
    List(ContainerElemTy),
    Map(ContainerElemTy, ContainerElemTy),
}

/// `≡` is the only equality that matters (plan §2.1); pointer equality of
/// the Rc behind `Struct`/`RefStruct` is irrelevant, the nominal name + form decides.
impl PartialEq for L1Ty {
    fn eq(&self, other: &Self) -> bool {
        self.exact_eq(other)
    }
}

/// Relation between a source expression and a destination type. A framed
/// boundary may defer unknown values to runtime. Pinned positions, including
/// splice parameters and container elements, require an exact match.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeRelation {
    Exact,
    Coercible,
    Unresolved,
    Incompatible,
}

impl L1Ty {
    pub fn relation_to(&self, target: &Self) -> TypeRelation {
        use TypeRelation::*;
        if self.exact_eq(target) {
            return Exact;
        }
        if !self.is_known() || !target.is_known() {
            return Unresolved;
        }
        match (self, target) {
            (Self::Scalar(src), Self::Scalar(dst)) if src.can_cast_param_to(*dst) => Coercible,
            (Self::Struct(_), Self::Scalar(ValueTy::Bytes))
            | (Self::Scalar(ValueTy::Bytes), Self::Struct(_))
            | (Self::Scalar(ValueTy::Compo), Self::RefStruct(_))
            | (
                Self::RefStruct(_) | Self::List(_) | Self::Map(_, _),
                Self::Scalar(ValueTy::Compo),
            ) => Coercible,
            _ => Incompatible,
        }
    }

    pub fn scalar(&self) -> Option<ValueTy> {
        match self {
            L1Ty::Scalar(t) => Some(*t),
            _ => None,
        }
    }

    pub fn struct_name(&self) -> Option<&str> {
        match self {
            L1Ty::Struct(s) => Some(&s.name),
            _ => None,
        }
    }

    pub fn ref_struct_name(&self) -> Option<&str> {
        match self {
            L1Ty::RefStruct(s) => Some(&s.name),
            _ => None,
        }
    }

    pub fn is_container(&self) -> bool {
        matches!(self, L1Ty::List(_) | L1Ty::Map(_, _))
    }

    pub fn is_known(&self) -> bool {
        !matches!(self, L1Ty::Unknown | L1Ty::Dynamic | L1Ty::Opaque)
    }

    /// Exact equality `≡` (plan §2.1/§3.1): scalar same width+family; struct
    /// same nominal name and form; container same kind and exact element/key
    /// types. Dynamic/Unknown equal nothing.
    pub fn exact_eq(&self, other: &L1Ty) -> bool {
        match (self, other) {
            (L1Ty::Scalar(a), L1Ty::Scalar(b)) => a == b,
            (L1Ty::Struct(a), L1Ty::Struct(b)) => a.name == b.name,
            (L1Ty::RefStruct(a), L1Ty::RefStruct(b)) => a.name == b.name,
            (L1Ty::List(a), L1Ty::List(b)) => a.exact_eq(b),
            (L1Ty::Map(k1, v1), L1Ty::Map(k2, v2)) => k1.exact_eq(k2) && v1.exact_eq(v2),
            _ => false,
        }
    }
}
