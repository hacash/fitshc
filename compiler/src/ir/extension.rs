//! Information and operations which cannot occur in serialized VM code.
use super::*;
use crate::rt::{TokenSpan, ValueTy};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Debug, Clone)]
pub struct IRNodeWrapOne {
    pub node: Box<FitIR>,
}
#[derive(Debug, Clone)]
pub struct IRNodeTyped {
    pub hrtv: bool,
    pub node: TypedOperand,
    pub l1: L1Ty,
}

impl IRNodeTyped {
    pub fn new(hrtv: bool, node: Box<FitIR>, l1: L1Ty) -> Self {
        Self {
            hrtv,
            node: TypedOperand::new(TypedOp::Retype(node), 0..0),
            l1,
        }
    }
    #[cfg(feature = "syntax")]
    pub(crate) fn construction(l1: L1Ty, fields: Vec<Box<FitIR>>, check_size: bool) -> Self {
        let (schema, reference) = match &l1 {
            L1Ty::Struct(s) => (s.clone(), false),
            L1Ty::RefStruct(s) => (s.clone(), true),
            _ => unreachable!(),
        };
        Self {
            hrtv: true,
            node: TypedOperand::new(
                TypedOp::Construct {
                    schema,
                    reference,
                    fields,
                    check_size,
                },
                0..0,
            ),
            l1,
        }
    }
    fn literal(&self, f: &fitsh_view::lang::Formater<'_, FitExt>) -> Option<String> {
        use crate::lang::escape_ident_name;
        match self.node.operation() {
            TypedOp::Construct {
                schema,
                fields,
                reference,
                ..
            } => {
                let prefix = if *reference { "ref " } else { "" };
                let fields: Vec<_> = schema
                    .fields
                    .iter()
                    .zip(fields)
                    .map(|(field, value)| {
                        format!(
                            "{}: {}",
                            escape_ident_name(&field.name),
                            f.print_inline(value)
                        )
                    })
                    .collect();
                Some(format!(
                    "{}{}{} {{ {} }}",
                    f.line_prefix(),
                    prefix,
                    escape_ident_name(&schema.name),
                    fields.join(", ")
                ))
            }
            TypedOp::FieldWrite(write) => Some(write.print(f)),
            TypedOp::Guard(plan) if plan.site == GuardSite::Entry => Some(String::new()),
            TypedOp::Guard(plan) if plan.site == GuardSite::Erase => Some(format!(
                "{}({} as bytes)",
                f.line_prefix(),
                f.print_inline(&plan.value)
            )),
            TypedOp::Guard(plan) if plan.site == GuardSite::Cast => {
                let ty = match &plan.target {
                    L1Ty::Struct(s) => escape_ident_name(&s.name),
                    L1Ty::RefStruct(s) => format!("ref {}", escape_ident_name(&s.name)),
                    _ => return None,
                };
                Some(format!(
                    "{}({} as {})",
                    f.line_prefix(),
                    f.print_inline(&plan.value),
                    ty
                ))
            }
            TypedOp::Guard(plan) if plan.site == GuardSite::Exit => {
                Some(f.print(plan.value.as_ref()))
            }
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct IRNodeConstRef {
    pub span: Option<TokenSpan>,
    pub name: std::sync::Arc<str>,
    pub node: Box<FitIR>,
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
pub struct IRNodeFieldRead {
    pub span: Option<TokenSpan>,
    pub path: Vec<String>,
    pub read: Box<FitIR>,
    // Assignment consumes this copy instead of evaluating the receiver twice.
    pub base: Box<FitIR>,
    pub off: u16,
    pub len: u16,
    pub leaf: ValueTy,
    pub is_var: bool,
    pub base_kind: FieldBaseKind,
    pub l1: L1Ty,
}

#[derive(Debug, Clone)]
pub struct LocatedAssert {
    pub node: Box<FitIR>,
    pub span: TokenSpan,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq, Default)]
pub enum SpliceRetMode {
    #[default]
    PassThrough,
    SlotExit {
        slot: u8,
    },
    StackExit,
    VoidExit,
}

#[derive(Default, Debug)]
pub struct SpliceExitCtx {
    pub mode: SpliceRetMode,
    pub early_count: usize,
}

#[derive(Debug, Clone)]
pub struct IRNodeSpliceRet {
    pub node: Box<FitIR>,
    pub ctx: Rc<RefCell<SpliceExitCtx>>,
    pub early: bool,
}

#[derive(Debug, Clone)]
pub struct IRNodeSpliceBody {
    pub span: Option<TokenSpan>,
    pub subs: Vec<Box<FitIR>>,
    pub inst: Bytecode,
    pub ctx: Rc<RefCell<SpliceExitCtx>>,
    pub name: String,
    pub param_count: usize,
}

impl IRNodeSpliceBody {
    pub(crate) fn result_slot(&self) -> Option<u8> {
        match self.ctx.borrow().mode {
            SpliceRetMode::SlotExit { slot } => Some(slot),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Compound {
    pub op: Bytecode,
    pub kind: CompoundKind,
}

impl Compound {
    pub(super) fn compact_local(&self) -> Option<(&FitIR, u8, crate::rt::LxOp)> {
        let CompoundKind::Local { slot, value } = &self.kind else {
            return None;
        };
        if *slot >= crate::lang::compound::LOCAL_COMPOUND_XOP_LIMIT {
            return None;
        }
        Some((value, *slot, crate::lang::compound::assignment_op(self.op)?))
    }
}

#[derive(Debug, Clone)]
pub enum CompoundKind {
    Item {
        value: Box<FitIR>,
        receiver: Box<FitIR>,
        index: Box<FitIR>,
    },
    Local {
        slot: u8,
        value: Box<FitIR>,
    },
}

// Keep the larger source records indirect. The size of a core instruction
// must not grow with a field schema or its diagnostic information.
macro_rules! extensions {
    ($($variant:ident $record:ident $get:ident;)*) => {
        #[derive(Debug, Clone)]
        pub enum FitExt { $($variant(Box<$record>),)* }
        pub trait FitAccess {
            $(fn $get(&self) -> Option<&$record>;)*
        }
        impl FitAccess for FitIR {
            $(fn $get(&self) -> Option<&$record> {
                match self { IR::Ext(FitExt::$variant(n)) => Some(n), _ => None }
            })*
        }
        $(impl From<$record> for FitIR {
            fn from(record: $record) -> Self { IR::Ext(FitExt::$variant(Box::new(record))) }
        })*
    }
}
extensions! {
    Compound Compound as_compound;
    WrapOne IRNodeWrapOne as_wrap_one;
    Typed IRNodeTyped as_typed;
    ConstRef IRNodeConstRef as_const_ref;
    FieldRead IRNodeFieldRead as_field_read;
    SpliceBody IRNodeSpliceBody as_splice_body;
    SpliceRet IRNodeSpliceRet as_splice_ret;
    LocatedAssert LocatedAssert as_located_assert;
}

impl FitExt {
    pub fn children(&self) -> Vec<&FitIR> {
        match self {
            Self::Compound(c) => match &c.kind {
                CompoundKind::Item {
                    value,
                    receiver,
                    index,
                } => vec![value, receiver, index],
                CompoundKind::Local { value, .. } => vec![value],
            },
            Self::SpliceBody(b) => b.subs.iter().map(Box::as_ref).collect(),
            _ => vec![self.operand()],
        }
    }
    pub(super) fn operand(&self) -> &FitIR {
        match self {
            Self::WrapOne(w) => &w.node,
            Self::Typed(t) => &t.node,
            Self::ConstRef(c) => &c.node,
            Self::FieldRead(f) => &f.read,
            Self::SpliceRet(r) => &r.node,
            Self::LocatedAssert(a) => &a.node,
            Self::SpliceBody(_) | Self::Compound(_) => {
                unreachable!("operation has multiple operands")
            }
        }
    }
}

impl IRExtension for FitExt {
    fn bytecode(&self) -> u8 {
        match self {
            Self::Compound(c) if c.compact_local().is_some() => Bytecode::XOP as u8,
            Self::Compound(_) => Bytecode::IRLIST as u8,
            Self::Typed(t) => t.node.opcode(),
            Self::SpliceBody(b) => b.inst as u8,
            _ => self.operand().bytecode(),
        }
    }
    fn hasretval(&self) -> bool {
        match self {
            Self::Compound(_) => false,
            Self::Typed(t) => t.hrtv,
            Self::SpliceRet(r) if r.early && r.ctx.borrow().mode != SpliceRetMode::PassThrough => {
                r.ctx.borrow().mode == SpliceRetMode::StackExit
            }
            Self::SpliceBody(b) => {
                b.inst == Bytecode::IRBLOCKR
                    && (b.result_slot().is_some() || b.subs.last().is_some_and(|s| s.hasretval()))
            }
            _ => self.operand().hasretval(),
        }
    }
    fn subs(&self) -> usize {
        match self {
            Self::Compound(_) => self.children().len(),
            Self::SpliceBody(b) => b.subs.len(),
            Self::SpliceRet(_) | Self::WrapOne(_) => 1,
            _ => self.operand().subs(),
        }
    }
    fn print(&self) -> String {
        match self {
            Self::Compound(c) => format!("compound {:?} {:?}", c.op, c.kind),
            Self::WrapOne(w) => format!("({})", w.node.print()),
            Self::SpliceBody(b) => format!(
                "inline {} {:?}",
                b.name,
                b.subs.iter().map(|n| n.print()).collect::<Vec<_>>()
            ),
            _ => self.operand().print(),
        }
    }
}

impl fitsh_view::lang::PrintExtension for FitExt {
    const REBUILDS_LOCALS: bool = true;
    fn parenthesized(&self) -> bool {
        matches!(self, Self::WrapOne(_))
    }

    fn print_extension(&self, f: &fitsh_view::lang::Formater<'_, Self>) -> String {
        match self {
            Self::ConstRef(c) => f.constant_reference(&c.name, &c.node),
            Self::Typed(t) => t.literal(f).unwrap_or_else(|| f.print(t.node.as_ref())),
            Self::FieldRead(field) if !field.path.is_empty() => {
                let path = field
                    .path
                    .iter()
                    .map(|s| crate::lang::escape_ident_name(s))
                    .collect::<Vec<_>>();
                format!(
                    "{}{}.{}",
                    f.line_prefix(),
                    f.print_inline(&field.base),
                    path.join(".")
                )
            }
            Self::Compound(c) => {
                let op = crate::lang::compound::assign_symbol(c.op)
                    .expect("checked arithmetic operator");
                let (lhs, rhs) = match &c.kind {
                    CompoundKind::Item {
                        value,
                        receiver,
                        index,
                    } => (
                        format!("{}[{}]", f.print_inline(receiver), f.print_inline(index)),
                        value,
                    ),
                    CompoundKind::Local { slot, value } => (f.slot_name_display(*slot), value),
                };
                format!("{}{lhs} {op} {}", f.line_prefix(), f.print_inline(rhs))
            }
            Self::WrapOne(w) => format!("({})", f.print_inline(&w.node)),
            Self::SpliceBody(b) => {
                // Parameters are bound in source order before the expanded body.
                let args = b
                    .subs
                    .iter()
                    .take(b.param_count)
                    .map(|p| {
                        let arg = p.as_param1_single().map_or(p.as_ref(), |n| n.subx.as_ref());
                        f.print_inline(arg)
                    })
                    .collect::<Vec<_>>();
                format!(
                    "{}{}({})",
                    f.line_prefix(),
                    crate::lang::escape_ident_name(&b.name),
                    args.join(", ")
                )
            }
            Self::SpliceRet(r) => format!("return {}", f.print_inline(&r.node)),
            _ => f.print(self.operand()),
        }
    }
}
