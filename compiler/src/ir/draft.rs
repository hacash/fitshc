//! During parsing, names, parentheses and inline exits still affect grammar,
//! folding or allocation. All such markers are consumed by finalize_body.
pub(crate) use super::*;
use crate::rt::TokenSpan;
use std::{cell::RefCell, rc::Rc, sync::Arc};

pub type FitIR = IR<FitExt>;
aliases!();

pub type Convert = super::Convert<FitExt>;
pub type Construct = super::Construct<FitExt>;
pub type ItemUpdate = super::ItemUpdate<FitExt>;
pub type LocalUpdate = super::LocalUpdate<FitExt>;
pub type FieldAccess = super::FieldAccess<FitExt, Option<TokenSpan>>;
pub type FieldRead = super::FieldRead<FitExt, Option<TokenSpan>>;
pub type FieldWrite = super::FieldWrite<FitExt, Option<TokenSpan>>;
pub type FieldUpdate = super::FieldUpdate<FitExt, Option<TokenSpan>>;

operations! {
    WrapOne IRNodeWrapOne as_wrap_one;
    ConstRef IRNodeConstRef as_const_ref;
    SpliceBody IRNodeSpliceBody as_splice_body;
    SpliceRet IRNodeSpliceRet as_splice_ret;
    LocatedAssert LocatedAssert as_located_assert;
    OperandFacts OperandFacts as_operand_facts;
}
#[derive(Debug, Clone)]
pub struct IRNodeWrapOne {
    pub node: Box<FitIR>,
}
#[derive(Debug, Clone)]
pub struct IRNodeConstRef {
    pub span: Option<TokenSpan>,
    pub name: std::sync::Arc<str>,
    pub node: Box<FitIR>,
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
    pub node: Option<Box<FitIR>>,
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
pub struct Immediate {
    pub argument: u8,
    pub name: Arc<str>,
    pub span: Option<TokenSpan>,
}

#[derive(Debug, Clone)]
pub struct OperandFacts {
    pub node: Box<FitIR>,
    pub uses: Vec<Immediate>,
    pub read_type: Option<L1Ty>,
}

pub fn with_immediates(node: Box<FitIR>, uses: Vec<Immediate>) -> Box<FitIR> {
    if uses.is_empty() {
        node
    } else {
        boxed(OperandFacts {
            node,
            uses,
            read_type: None,
        })
    }
}

/// Remember the type when a slot is read. A later operand can assign a
/// different type to the same slot before the enclosing expression is checked.
pub fn with_read_type(mut node: Box<FitIR>, read_type: L1Ty) -> Box<FitIR> {
    if let IR::Ext(FitExt::OperandFacts(facts)) = node.as_mut() {
        facts.read_type = Some(read_type);
        return node;
    }
    boxed(OperandFacts {
        node,
        uses: Vec::new(),
        read_type: Some(read_type),
    })
}

pub fn read_type(node: &FitIR) -> Option<&L1Ty> {
    node.as_operand_facts()?.read_type.as_ref()
}

pub fn strip_operand_facts(node: &FitIR) -> &FitIR {
    node.as_operand_facts().map_or(node, |n| &n.node)
}

impl IRExtension for FitExt {
    operation_metadata!(
        WrapOne,
        ConstRef,
        SpliceBody,
        SpliceRet,
        LocatedAssert,
        OperandFacts
    );
    fn print(&self) -> String {
        format!("{self:?}")
    }
}

macro_rules! transparent {
    ($($kind:ident),*) => {
        $(impl $kind {
            fn bytecode(&self) -> u8 {self.node.bytecode()}
            fn return_value(&self) -> bool {self.node.return_value()}
            fn subs(&self) -> usize {self.node.subs()}
        })*
    };
}
transparent!(IRNodeConstRef, LocatedAssert, OperandFacts);
impl IRNodeWrapOne {
    fn bytecode(&self) -> u8 {
        self.node.bytecode()
    }
    fn return_value(&self) -> bool {
        self.node.return_value()
    }
    fn subs(&self) -> usize {
        1
    }
}
impl IRNodeSpliceBody {
    fn bytecode(&self) -> u8 {
        self.inst as u8
    }
    fn return_value(&self) -> bool {
        self.inst == Bytecode::IRBLOCKR
            && (self.result_slot().is_some() || self.subs.last().is_some_and(|s| s.return_value()))
    }
    fn subs(&self) -> usize {
        self.subs.len()
    }
}
impl IRNodeSpliceRet {
    fn bytecode(&self) -> u8 {
        self.node
            .as_ref()
            .map_or(Bytecode::IRLEAVE as u8, |n| n.bytecode())
    }
    fn return_value(&self) -> bool {
        let mode = self.ctx.borrow().mode;
        if self.early && mode != SpliceRetMode::PassThrough {
            mode == SpliceRetMode::StackExit
        } else {
            self.node.as_ref().is_some_and(|n| n.return_value())
        }
    }
    fn subs(&self) -> usize {
        usize::from(self.node.is_some())
    }
}
pub(crate) use super::finalize::from_fit;

impl FitExt {
    semantic_inputs! {
        Self::WrapOne(w) => vec![&w.node],
        Self::ConstRef(c) => vec![&c.node],
        Self::SpliceRet(r) => r.node.as_deref().into_iter().collect(),
        Self::SpliceBody(b) => b.subs.iter().map(Box::as_ref).collect(),
        Self::LocatedAssert(a) => vec![&a.node],
        Self::OperandFacts(i) => vec![&i.node],
    }
}
