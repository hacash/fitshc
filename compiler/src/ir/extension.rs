//! The seven source-level operations. Only the parser's private instance
//! includes transient markers. The public instance cannot contain one.
use super::*;
use crate::rt::{LxOp, ValueTy};

impl Construct {
    fn literal(&self, f: &fitsh_view::lang::Formater<'_, FitExt>) -> String {
        use crate::lang::escape_ident_name;
        let (schema, reference) = self.schema();
        let prefix = if reference { "ref " } else { "" };
        let fields: Vec<_> = schema
            .fields
            .iter()
            .zip(&self.fields)
            .map(|(field, value)| {
                format!(
                    "{}: {}",
                    escape_ident_name(&field.name),
                    f.print_inline(value)
                )
            })
            .collect();
        format!(
            "{}{}{} {{ {} }}",
            f.line_prefix(),
            prefix,
            escape_ident_name(&schema.name),
            fields.join(", ")
        )
    }
}
impl Convert {
    fn target_name(&self) -> Option<String> {
        use crate::lang::escape_ident_name;
        let element = |elem: &ContainerElemTy| match elem {
            ContainerElemTy::Scalar(t) => t.name().to_string(),
            ContainerElemTy::Struct(s) => escape_ident_name(&s.name),
        };
        let ty = match &self.target {
            L1Ty::Scalar(ValueTy::Compo) => "list".to_string(),
            L1Ty::List(elem) => format!("list<{}>", element(elem)),
            L1Ty::Map(k, v) => format!("map<{}, {}>", element(k), element(v)),
            L1Ty::Struct(s) => escape_ident_name(&s.name),
            L1Ty::RefStruct(s) => format!("ref {}", escape_ident_name(&s.name)),
            _ => return None,
        };
        Some(ty)
    }
    fn literal(&self, f: &fitsh_view::lang::Formater<'_, FitExt>) -> Option<String> {
        match self.site {
            GuardSite::Entry => Some(String::new()),
            GuardSite::Erase => Some(format!(
                "{}({} as bytes)",
                f.line_prefix(),
                f.print_inline(&self.value)
            )),
            GuardSite::Cast => {
                let ty = self.target_name()?;
                Some(format!(
                    "{}({} as {})",
                    f.line_prefix(),
                    f.print_inline(&self.value),
                    ty
                ))
            }
            GuardSite::Exit | GuardSite::Binding | GuardSite::Local => Some(f.print(&*self.value)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldBaseKind {
    Slot(u8),
    ItemGet,
    RefItem(u8),
    RefNested { ref_idx: u8 },
    Opaque,
}

#[derive(Debug, Clone)]
pub struct FieldAccess<X = FitExt, S = ()> {
    // Only the parser instance carries a position. Public operations use ().
    #[cfg_attr(not(feature = "syntax"), allow(dead_code))]
    pub(crate) span: S,
    pub path: Vec<String>,
    pub base: Box<IR<X>>,
    pub off: u16,
    pub len: u16,
    pub leaf: ValueTy,
    pub is_var: bool,
    pub base_kind: FieldBaseKind,
    pub l1: L1Ty,
}

#[derive(Debug, Clone)]
pub struct LocalUpdate<X = FitExt> {
    pub op: LxOp,
    pub slot: u8,
    pub value: Box<IR<X>>,
}
impl<X> LocalUpdate<X> {
    pub(super) fn compact_local(&self) -> Option<(&IR<X>, u8, LxOp)> {
        if self.slot >= crate::lang::compound::LOCAL_COMPOUND_XOP_LIMIT {
            return None;
        }
        Some((&self.value, self.slot, self.op))
    }
}

#[derive(Debug, Clone)]
pub struct ItemUpdate<X = FitExt> {
    pub op: LxOp,
    pub value: Box<IR<X>>,
    pub receiver: Box<IR<X>>,
    pub index: Box<IR<X>>,
}

// Keep the larger source records indirect. The size of a core instruction
// must not grow with a field schema or its diagnostic information.
// Only the final tree has the optional @expanded backend projection.
macro_rules! operations {
    ($(@$projection:ident)? $($kind:ident $record:ident $getter:ident;)*) => {
        extensions! {
            $(@$projection)?
            Construct Construct as_construct;
            Convert Convert as_convert;
            LocalUpdate LocalUpdate as_local_update;
            ItemUpdate ItemUpdate as_item_update;
            FieldRead FieldRead as_field_read;
            FieldWrite FieldWrite as_field_write;
            FieldUpdate FieldUpdate as_field_update;
            $($kind $record $getter;)*
        }
    }
}
macro_rules! extensions {
    ($(@$projection:ident)? $($variant:ident $record:ident $get:ident;)*) => {
        #[derive(Debug, Clone)]
        pub enum FitExt { $($variant(Box<$record>),)* }
        #[allow(dead_code)]
        pub trait FitAccess {
            fn inputs(&self) -> Vec<&FitIR>;
            $(fn $projection(&self) -> Option<&FitIR>;)?
            $(fn $get(&self) -> Option<&$record>;)*
        }
        impl FitAccess for FitIR {
            fn inputs(&self) -> Vec<&FitIR> {
                match self { IR::Ext(ext) => ext.children(), _ => self.children() }
            }
            $(fn $projection(&self) -> Option<&FitIR> {
                match self { IR::Ext(ext) => ext.$projection(), _ => None }
            })?
            $(fn $get(&self) -> Option<&$record> {
                match self { IR::Ext(FitExt::$variant(n)) => Some(n), _ => None }
            })*
        }
        $(impl From<$record> for FitIR {
            fn from(record: $record) -> Self { IR::Ext(FitExt::$variant(Box::new(record))) }
        })*
    }
}
operations!(@expanded);

macro_rules! semantic_inputs {
    ($($pattern:pat => $values:expr),* $(,)?) => {
        /// The semantic preorder uses only these inputs. Expansion caches
        /// are never traversed alongside the source expression.
        pub fn children(&self) -> Vec<&FitIR> {
            match self {
                Self::Construct(c) => c.fields.iter().map(Box::as_ref).collect(),
                Self::Convert(c) => vec![&c.value],
                Self::FieldRead(r) => vec![&r.field.base],
                Self::FieldWrite(w) => vec![&w.field.base, &w.value],
                Self::FieldUpdate(u) => vec![&u.value, &u.field.base],
                Self::LocalUpdate(u) => vec![&u.value],
                Self::ItemUpdate(u) => vec![&u.value, &u.receiver, &u.index],
                $($pattern => $values,)*
            }
        }
    };
}
impl FitExt {
    semantic_inputs!();
}

macro_rules! operation_metadata {
    ($($temp:ident),*) => {
        fn bytecode(&self) -> u8 {
            match self {
                Self::LocalUpdate(c) if c.compact_local().is_some() => Bytecode::XOP as u8,
                Self::LocalUpdate(_) | Self::ItemUpdate(_) => Bytecode::IRLIST as u8,
                Self::Construct(c) => match &c.l1 {
                    L1Ty::Struct(s) if s.is_fixed() && c.fields.len() == 1 => Bytecode::CBYTES as u8,
                    _ => Bytecode::IRLISTR as u8,
                },
                Self::Convert(c) if c.strength == AsDecodeStrength::Retype => {
                    if matches!(c.source, DecodeSource::Freeze { .. }) {
                        if matches!(&c.target, L1Ty::Struct(s) if s.is_fixed()) {
                            Bytecode::ITEMCAT as u8
                        } else {
                            Bytecode::IRLISTR as u8
                        }
                    } else {
                        c.value.bytecode()
                    }
                }
                Self::Convert(c) => {
                    if c.site == GuardSite::Entry {
                        Bytecode::IRLIST as u8
                    } else {
                        Bytecode::IRLISTR as u8
                    }
                }
                Self::FieldRead(r) => r.field.opcode() as u8,
                Self::FieldWrite(_) | Self::FieldUpdate(_) => Bytecode::IRLIST as u8,
                $(Self::$temp(t) => t.bytecode(),)*
            }
        }
        fn return_value(&self) -> bool {
            match self {
                Self::LocalUpdate(_) | Self::ItemUpdate(_) => false,
                Self::Construct(_) | Self::FieldRead(_) => true,
                Self::Convert(c) if matches!(c.site, GuardSite::Binding | GuardSite::Local) => c.value.return_value(),
                Self::Convert(c) => c.site != GuardSite::Entry,
                Self::FieldWrite(_) | Self::FieldUpdate(_) => false,
                $(Self::$temp(t) => t.return_value(),)*
            }
        }
        fn subs(&self) -> usize {
            match self {
                Self::LocalUpdate(_) | Self::FieldRead(_) | Self::Convert(_) => 1,
                Self::Construct(c) => c.fields.len(),
                Self::FieldWrite(_) | Self::FieldUpdate(_) => 2,
                Self::ItemUpdate(_) => 3,
                $(Self::$temp(t) => t.subs(),)*
            }
        }
    };
}

impl IRExtension for FitExt {
    operation_metadata!();
    fn print(&self) -> String {
        match self {
            Self::LocalUpdate(u) => {
                format!("local {} {} {}", u.slot, u.op.symbol(), u.value.print())
            }
            Self::ItemUpdate(u) => format!(
                "item {} {} {} {}",
                u.receiver.print(),
                u.index.print(),
                u.op.symbol(),
                u.value.print()
            ),
            _ => self.expanded().expect("typed operation").print(),
        }
    }
}

impl fitsh_view::lang::PrintExtension for FitExt {
    const REBUILDS_LOCALS: bool = true;

    fn frame_inputs(&self) -> (std::ops::Range<u8>, Vec<&FitIR>) {
        (
            self.cache().map_or(0..0, |c| c.temps.clone()),
            self.children(),
        )
    }

    fn local_type(&self) -> Option<String> {
        match self {
            Self::Convert(c) if c.site == GuardSite::Local => c.target_name(),
            _ => None,
        }
    }
    fn source_constants<'a>(
        body: &'a IRNodeArray,
        map: &'a crate::rt::SourceMap,
    ) -> Vec<(&'a FitIR, &'a std::sync::Arc<str>)> {
        super::lower::source_constants(body, map)
    }

    fn print_extension(&self, f: &fitsh_view::lang::Formater<'_, Self>) -> String {
        match self {
            Self::Construct(c) => c.literal(f),
            Self::Convert(c) => c
                .literal(f)
                .unwrap_or_else(|| f.print(self.expanded().expect("conversion"))),
            Self::FieldRead(r) if !r.field.path.is_empty() => {
                let path = r
                    .field
                    .path
                    .iter()
                    .map(|s| crate::lang::escape_ident_name(s))
                    .collect::<Vec<_>>();
                format!(
                    "{}{}.{}",
                    f.line_prefix(),
                    f.print_inline(&r.field.base),
                    path.join(".")
                )
            }
            Self::FieldWrite(w) => format!("{} = {}", w.field.print(f), f.print_inline(&w.value)),
            Self::FieldUpdate(u) => format!(
                "{} {} {}",
                u.field.print(f),
                u.op.symbol(),
                f.print_inline(&u.value)
            ),
            Self::LocalUpdate(u) => {
                let op = u.op.symbol();
                format!(
                    "{}{} {op} {}",
                    f.line_prefix(),
                    f.slot_name_display(u.slot),
                    f.print_inline(&u.value)
                )
            }
            Self::ItemUpdate(u) => {
                let op = u.op.symbol();
                format!(
                    "{}{}[{}] {op} {}",
                    f.line_prefix(),
                    f.print_inline(&u.receiver),
                    f.print_inline(&u.index),
                    f.print_inline(&u.value)
                )
            }
            Self::FieldRead(_) => f.print(self.expanded().expect("field read")),
        }
    }
}
