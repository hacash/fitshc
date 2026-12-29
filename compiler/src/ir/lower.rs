//! Eliminate frontend operations before either serialization or emission.
//! A source marker addresses a node by preorder, independent of branch layout.
use super::*;
use crate::rt::{ItrErr, ItrErrCode, TokenSpan, VmrtRes};
use Bytecode::*;
use std::ops::Range;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub enum Origin {
    Constant(Arc<str>),
    Assertion(TokenSpan),
    Inline(String),
    Field { offset: u16, width: u16 },
}

#[derive(Debug, Clone)]
pub struct Mapping {
    pub source: Origin,
    pub span: Option<TokenSpan>,
    /// Preorder VmIR node of the innermost enclosing inline call.
    /// This remains valid when mappings are sorted by emitted offset.
    pub expanded_from: Option<usize>,
    pub node: usize,
    pub bytes: Range<usize>,
}

#[derive(Default)]
struct Lowering {
    trace: bool,
    count: usize,
    sources: Vec<Mapping>,
    inline_parent: Option<usize>,
    // Number of open explicit blocks at entry to the current inlined body.
    targets: Vec<usize>,
}

fn compile_error(msg: &str) -> ItrErr {
    ItrErr::new(ItrErrCode::CompileError, msg)
}

impl Lowering {
    fn mark(&mut self, origin: Origin, span: Option<TokenSpan>) {
        if self.trace {
            self.sources.push(Mapping {
                node: self.count,
                source: origin,
                span,
                expanded_from: self.inline_parent,
                bytes: 0..0,
            });
        }
    }

    fn array(&mut self, block: &IRNodeArray, depth: usize) -> VmrtRes<VmIR> {
        self.count += 1;
        let children = self.sequence(&block.subs, depth)?;
        Ok(IR::Array(wire::IRNodeArray {
            inst: block.inst,
            subs: children,
        }))
    }

    fn sequence(&mut self, children: &[Box<FitIR>], depth: usize) -> VmrtRes<Vec<Box<VmIR>>> {
        children
            .iter()
            .map(|n| self.node(n, depth).map(IR::boxed))
            .collect()
    }

    fn node(&mut self, ir: &FitIR, depth: usize) -> VmrtRes<VmIR> {
        match ir {
            IR::Array(a) => self.array(a, depth + usize::from(a.inst != IRLIST)),
            IR::Ext(ext) => {
                match ext {
                    FitExt::Typed(t) => {
                        if let TypedOp::FieldWrite(write) = t.node.operation() {
                            self.mark(
                                Origin::Field {
                                    offset: write.off,
                                    width: write.len,
                                },
                                write.span,
                            );
                        }
                        let mut value = self.node(&t.node, depth)?;
                        // A guard sequence can leave its result below the
                        // predicate consumed by its final AST. Retain the
                        // proven stack result when erasing the source type.
                        if t.hrtv
                            && !value.hasretval()
                            && let IR::Array(list) = &mut value
                            && list.inst == IRLIST
                        {
                            list.push(wire::IRNodeTopStackValue {}.boxed());
                            self.count += 1;
                        }
                        return Ok(value);
                    }
                    FitExt::Compound(c) => return self.compound(c, depth),
                    FitExt::ConstRef(n) => self.mark(Origin::Constant(n.name.clone()), n.span),
                    FitExt::LocatedAssert(n) => self.mark(Origin::Assertion(n.span), Some(n.span)),
                    FitExt::FieldRead(n) => self.mark(
                        Origin::Field {
                            offset: n.off,
                            width: n.len,
                        },
                        n.span,
                    ),
                    FitExt::SpliceBody(b) => return self.inline(b, depth),
                    FitExt::SpliceRet(r) if r.early => return self.exit(r, depth),
                    _ => {}
                }
                self.node(ext.operand(), depth)
            }
            _ => {
                self.count += 1;
                ir.try_map_children(|child| self.node(child, depth), |_| unreachable!())
            }
        }
    }

    // Keep the RHS-first evaluation order and the exact stack fragment used
    // by both assembly and decompilation. The RV64 backend uses the operands
    // directly, so no stack instructions exist in FitIR.
    fn compound(&mut self, c: &Compound, depth: usize) -> VmrtRes<VmIR> {
        use crate::lang::compound::{item_compound_raw, local_compound_raw};
        self.count += 1;
        if let Some((value, slot, op)) = c.compact_local() {
            let mark = crate::rt::encode_local_operand_mark(op, slot)?;
            return Ok(*wire::push_single_p1(
                XOP,
                mark,
                self.node(value, depth)?.boxed(),
            ));
        }
        let mut list = wire::IRNodeArray::new_list();
        match &c.kind {
            CompoundKind::Item {
                value,
                receiver,
                index,
            } => {
                for n in [value, receiver, index] {
                    list.push(self.node(n, depth)?.boxed());
                }
                let raw = item_compound_raw(c.op)
                    .ok_or_else(|| compile_error("invalid compound operator"))?;
                list.push(IRNodeBytecodes::new(raw.to_vec())?.boxed());
                list.push(wire::push_inst_noret(POP));
                self.count += 2;
            }
            CompoundKind::Local { value, slot } => {
                list.push(self.node(value, depth)?.boxed());
                let raw = local_compound_raw(c.op, *slot)
                    .ok_or_else(|| compile_error("invalid local compound operation"))?;
                list.push(IRNodeBytecodes::new(raw.to_vec())?.boxed());
                self.count += 1;
            }
        }
        Ok(IR::Array(list))
    }

    fn inline(&mut self, body: &IRNodeSpliceBody, depth: usize) -> VmrtRes<VmIR> {
        self.mark(Origin::Inline(body.name.clone()), body.span);
        let previous = self.inline_parent.replace(self.count);
        self.count += 1;
        let slot = body.result_slot();
        let target = depth + 1 + usize::from(slot.is_some());
        self.targets.push(target);
        // Preserve the source tail expression until both the result slot
        // and the destination block are known. The two PUT paths share
        // the same mode and slot, including nested early returns.
        let subs = if let Some(slot) = slot {
            self.count += 1; // inner statement block
            let mut items = Vec::with_capacity(body.subs.len());
            for (i, item) in body.subs.iter().enumerate() {
                if i + 1 == body.subs.len() && item.hasretval() {
                    self.count += 1; // fall-through PUT
                    items.push(wire::push_single_p1(
                        PUT,
                        slot,
                        self.node(item, target)?.boxed(),
                    ));
                } else {
                    items.push(self.node(item, target)?.boxed());
                }
            }
            self.count += 1; // final GET
            vec![
                IR::Array(wire::IRNodeArray {
                    inst: IRBLOCK,
                    subs: items,
                })
                .boxed(),
                wire::IRNodeParam1 {
                    hrtv: true,
                    inst: GET,
                    para: slot,
                    text: String::new(),
                }
                .boxed(),
            ]
        } else {
            self.sequence(&body.subs, target)?
        };
        self.targets.pop();
        self.inline_parent = previous;
        Ok(IR::Array(wire::IRNodeArray {
            inst: body.inst,
            subs,
        }))
    }

    fn exit(&mut self, ret: &IRNodeSpliceRet, depth: usize) -> VmrtRes<VmIR> {
        let target = *self
            .targets
            .last()
            .ok_or_else(|| compile_error("unbound inline return"))?;
        let mode = ret.ctx.borrow().mode;
        let wrap = matches!(mode, SpliceRetMode::SlotExit { .. })
            || (mode == SpliceRetMode::VoidExit && ret.node.as_empty().is_none());
        let depth_delta = (depth + usize::from(wrap))
            .checked_sub(target)
            .and_then(|d| u8::try_from(d).ok())
            .ok_or_else(|| compile_error("inline return exceeds block depth"))?;
        if wrap {
            self.count += 1;
            let expr = if let SpliceRetMode::SlotExit { slot } = mode {
                self.count += 1;
                wire::push_single_p1(PUT, slot, self.node(&ret.node, depth + 1)?.boxed())
            } else {
                self.node(&ret.node, depth + 1)?.boxed()
            };
            self.count += 1;
            let leave = IR::Leave {
                depth: depth_delta,
                value: None,
            };
            return Ok(IR::Array(wire::IRNodeArray {
                inst: IRBLOCK,
                subs: vec![expr, leave.boxed()],
            }));
        }
        self.count += 1;
        let value = match mode {
            SpliceRetMode::StackExit => Some(self.node(&ret.node, depth)?.boxed()),
            SpliceRetMode::VoidExit => None,
            _ => return Err(compile_error("invalid inline return mode")),
        };
        Ok(IR::Leave {
            depth: depth_delta,
            value,
        })
    }

    fn generate(self, ir: &VmIR) -> VmrtRes<(Vec<u8>, Vec<Mapping>)> {
        if self.sources.is_empty() {
            return Ok((hvm_codegen::codegen(ir)?, Vec::new()));
        }
        let (code, ranges) = hvm_codegen::codegen_traced(ir)?;
        if self.count != ranges.len() {
            return Err(compile_error("instruction map does not cover lowered tree"));
        }
        let mut map = self.sources;
        for entry in &mut map {
            entry.bytes = ranges[entry.node].clone();
        }
        map.sort_by_key(|m| m.bytes.start);
        Ok((code, map))
    }
}

pub fn lower(node: &FitIR) -> VmrtRes<VmIR> {
    Lowering::default().node(node, 0)
}

pub fn lower_body(body: &IRNodeArray) -> VmrtRes<VmIR> {
    Lowering::default().array(body, 0)
}

pub fn emit_with_map(body: &IRNodeArray) -> VmrtRes<(Vec<u8>, Vec<Mapping>)> {
    let mut context = Lowering {
        trace: true,
        ..Default::default()
    };
    let ir = context.array(body, 0)?;
    context.generate(&ir)
}

pub fn encode_body(body: &IRNodeArray) -> VmrtRes<Vec<u8>> {
    let IR::Array(body) = lower_body(body)? else {
        unreachable!()
    };
    body.serialize_body()
}

pub trait FitOps {
    fn serialize(&self) -> VmrtRes<Vec<u8>>;
    fn codegen(&self) -> VmrtRes<Vec<u8>>;
    fn codegen_into(&self, out: &mut Vec<u8>) -> crate::rt::VmrtErr {
        out.extend(self.codegen()?);
        Ok(())
    }
}

impl FitOps for FitIR {
    fn serialize(&self) -> VmrtRes<Vec<u8>> {
        lower(self)?.serialize()
    }
    fn codegen(&self) -> VmrtRes<Vec<u8>> {
        hvm_codegen::codegen(&lower(self)?)
    }
}

impl FitOps for IRNodeArray {
    fn serialize(&self) -> VmrtRes<Vec<u8>> {
        lower_body(self)?.serialize()
    }
    fn codegen(&self) -> VmrtRes<Vec<u8>> {
        hvm_codegen::codegen(&lower_body(self)?)
    }
}
