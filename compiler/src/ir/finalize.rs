//! Freeze one parser result. Visit semantic inputs in preorder as they enter
//! the final tree. The cursor includes synthetic instructions and skips
//! syntax-only markers. No temporary identity survives the visit.
use super::draft::{IRNodeSpliceBody, IRNodeSpliceRet, SpliceRetMode};
use super::*;
use crate::rt::{ItrErr, ItrErrCode, SourceMap, SourceOrigin, TokenSpan, VmrtRes};
use Bytecode::*;
use std::rc::Rc;

pub(crate) fn finalize_body(
    root: draft::IRNodeArray,
    map: &mut SourceMap,
    references: &mut C9BodyRecord,
) -> VmrtRes<IRNodeArray> {
    // The implicit root has an ordinal but is not a LEAVE target.
    let mut pass = Finalizer {
        count: 1,
        ..Default::default()
    };
    let body = IRNodeArray {
        inst: root.inst,
        subs: pass.sequence(&root.subs, 0)?,
    };
    references.recount(&pass.origins);
    map.set_origins(pass.count, pass.origins);
    Ok(body)
}

fn error(message: &str) -> ItrErr {
    ItrErr::new(ItrErrCode::CompileError, message)
}

#[derive(Default)]
struct Finalizer {
    count: usize,
    origins: Vec<SourceOrigin>,
    // Caller exits inside an argument still target the caller, even when
    // the callee surrounds the argument with additional explicit blocks.
    targets: Vec<(Rc<std::cell::RefCell<draft::SpliceExitCtx>>, usize)>,
}

fn map_field<X, Y, S, T: Default, E>(
    f: &FieldAccess<X, S>,
    map: impl FnOnce(&IR<X>) -> Result<IR<Y>, E>,
) -> Result<FieldAccess<Y, T>, E> {
    Ok(FieldAccess {
        span: T::default(),
        base: map(&f.base)?.boxed(),
        path: f.path.clone(),
        off: f.off,
        len: f.len,
        leaf: f.leaf,
        is_var: f.is_var,
        base_kind: f.base_kind,
        l1: f.l1.clone(),
    })
}

// Both draft -> final and injected constants -> draft use the same operand
// order and reuse layout/slot decisions, never an expansion cache.
macro_rules! map_operation {
    ($ext:expr, $from:ident, $visit:expr $(, $rest:pat => $result:expr)?) => {{
        let mut visit = $visit;
        match $ext {
            $from::Construct(c) => Construct {
                fields: c.fields.iter().map(|v| visit(v).map(IR::boxed)).collect::<Result<_, _>>()?,
                l1: c.l1.clone(),
                check_size: c.check_size,
                cache: c.cache.clone(),
            }.into(),
            $from::Convert(c) => Convert {
                value: visit(&c.value)?.boxed(),
                l1: c.l1.clone(),
                target: c.target.clone(),
                site: c.site,
                strength: c.strength,
                source: c.source,
                cache: c.cache.clone(),
            }.into(),
            $from::LocalUpdate(c) => LocalUpdate {
                value: visit(&c.value)?.boxed(),
                slot: c.slot,
                op: c.op,
            }.into(),
            $from::ItemUpdate(c) => ItemUpdate {
                value: visit(&c.value)?.boxed(),
                receiver: visit(&c.receiver)?.boxed(),
                index: visit(&c.index)?.boxed(),
                op: c.op,
            }.into(),
            $from::FieldRead(c) => FieldRead {
                field: map_field(&c.field, &mut visit)?,
                cache: c.cache.clone(),
            }.into(),
            $from::FieldWrite(c) => FieldWrite {
                field: map_field(&c.field, &mut visit)?,
                value: visit(&c.value)?.boxed(),
                cache: c.cache.clone(),
            }.into(),
            $from::FieldUpdate(c) => FieldUpdate {
                value: visit(&c.value)?.boxed(),
                field: map_field(&c.field, &mut visit)?,
                op: c.op,
                cache: c.cache.clone(),
            }.into(),
            $($rest => $result,)?
        }
    }}
}

pub(crate) fn from_fit(value: Box<FitIR>) -> Box<draft::FitIR> {
    fn inject(n: &FitIR) -> Result<draft::FitIR, std::convert::Infallible> {
        n.try_map_children(inject, |ext| Ok(map_operation!(ext, FitExt, inject)))
    }
    let Ok(node) = inject(&value);
    node.boxed()
}

impl Finalizer {
    fn mark(&mut self, source: Origin, span: Option<TokenSpan>, expected: impl Into<Box<[u8]>>) {
        self.origins.push(SourceOrigin {
            node: self.count,
            source,
            span,
            expected: expected.into(),
        });
    }

    fn sequence(
        &mut self,
        children: &[Box<draft::FitIR>],
        depth: usize,
    ) -> VmrtRes<Vec<Box<FitIR>>> {
        children
            .iter()
            .map(|child| self.node(child, depth).map(IR::boxed))
            .collect()
    }

    fn field(&mut self, field: &draft::FieldAccess) {
        self.mark(
            Origin::Field {
                offset: field.off,
                width: field.len,
            },
            field.span,
            [],
        );
    }

    fn node(&mut self, node: &draft::FitIR, depth: usize) -> VmrtRes<FitIR> {
        use draft::FitExt as D;
        if let IR::Ext(ext) = node {
            match ext {
                D::WrapOne(w) => return self.node(&w.node, depth),
                D::ConstRef(c) => {
                    self.mark(
                        Origin::Constant(c.name.clone()),
                        c.span,
                        literal_bytes(&c.node)?,
                    );
                    return self.node(&c.node, depth);
                }
                D::OperandFacts(p) => {
                    for use_site in &p.uses {
                        let argument = use_site.argument;
                        self.mark(
                            Origin::Immediate {
                                argument,
                                name: use_site.name.clone(),
                            },
                            use_site.span,
                            immediate_bytes(&p.node, argument)?,
                        );
                    }
                    return self.node(&p.node, depth);
                }
                D::LocatedAssert(a) => {
                    self.mark(Origin::Assertion(a.span), Some(a.span), []);
                    return self.node(&a.node, depth);
                }
                D::SpliceBody(b) => return self.inline(b, depth),
                D::SpliceRet(r) if r.early => return self.exit(r, depth),
                D::SpliceRet(r) => {
                    let expr = r
                        .node
                        .as_deref()
                        .ok_or_else(|| error("missing inline return value"))?;
                    return self.node(expr, depth);
                }
                D::FieldRead(r) => self.field(&r.field),
                D::FieldWrite(w) => self.field(&w.field),
                D::FieldUpdate(u) => self.field(&u.field),
                D::Construct(_) | D::Convert(_) | D::LocalUpdate(_) | D::ItemUpdate(_) => {}
            }
            self.count += 1;
            return Ok(map_operation!(
                ext,
                D,
                |child: &draft::FitIR| self.node(child, depth),
                _ => unreachable!("transient markers handled before numbering")
            ));
        }
        self.count += 1;
        let next = depth + usize::from(matches!(node, IR::IRBLOCK(_) | IR::IRBLOCKR(_)));
        // The parser temporarily carries the spelling of assignment targets
        // on GET0..GET3 and GET. After resolution the slot is authoritative.
        // A VmIR lift bypasses this pass and remains an exact in-memory copy.
        match node.view() {
            IRView::Leaf(op) => IRNodeLeaf::notext(op.inst).try_into_ir(),
            IRView::Param1(op) => IRNodeParam1 {
                inst: op.inst,
                para: op.para,
                text: String::new(),
            }
            .try_into_ir(),
            _ => node.try_map_children(|child| self.node(child, next), |_| unreachable!()),
        }
    }
    fn inline(&mut self, body: &IRNodeSpliceBody, depth: usize) -> VmrtRes<FitIR> {
        self.mark(Origin::Inline(body.name.clone()), body.span, []);

        self.count += 1;
        let slot = body.result_slot();
        let target = depth + 1 + usize::from(slot.is_some());
        self.targets.push((body.ctx.clone(), target));
        // Preserve the source tail expression until both the result slot
        // and the destination block are known. The two PUT paths share
        // the same mode and slot, including nested early returns.
        let subs = if let Some(slot) = slot {
            self.count += 1; // inner statement block
            let mut items = Vec::with_capacity(body.subs.len());
            for (i, item) in body.subs.iter().enumerate() {
                if i + 1 == body.subs.len() && item.return_value() {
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
                IR::from(wire::IRNodeArray {
                    inst: IRBLOCK,
                    subs: items,
                })
                .boxed(),
                wire::IRNodeParam1 {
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

        wire::IRNodeArray {
            inst: body.inst,
            subs,
        }
        .try_into_ir()
    }

    fn exit(&mut self, ret: &IRNodeSpliceRet, depth: usize) -> VmrtRes<FitIR> {
        let target = self
            .targets
            .iter()
            .rev()
            .find(|(ctx, _)| Rc::ptr_eq(ctx, &ret.ctx))
            .map(|(_, target)| *target)
            .ok_or_else(|| error("unbound inline return"))?;
        let mode = ret.ctx.borrow().mode;
        let wrap = matches!(mode, SpliceRetMode::SlotExit { .. })
            || (mode == SpliceRetMode::VoidExit && ret.node.is_some());
        let depth_delta = (depth + usize::from(wrap))
            .checked_sub(target)
            .and_then(|d| u8::try_from(d).ok())
            .ok_or_else(|| error("inline return exceeds block depth"))?;
        let operand = || {
            ret.node
                .as_deref()
                .ok_or_else(|| error("missing inline return value"))
        };
        if wrap {
            self.count += 1;
            let expr = if let SpliceRetMode::SlotExit { slot } = mode {
                self.count += 1;
                wire::push_single_p1(PUT, slot, self.node(operand()?, depth + 1)?.boxed())
            } else {
                self.node(operand()?, depth + 1)?.boxed()
            };
            self.count += 1;
            let leave = IR::IRLEAVE {
                depth: depth_delta,
                value: None,
            };
            return Ok(IR::from(wire::IRNodeArray {
                inst: IRBLOCK,
                subs: vec![expr, leave.boxed()],
            }));
        }
        self.count += 1;
        let value = match mode {
            SpliceRetMode::StackExit => Some(self.node(operand()?, depth)?.boxed()),
            SpliceRetMode::VoidExit => None,
            _ => return Err(error("invalid inline return mode")),
        };
        Ok(IR::IRLEAVE {
            depth: depth_delta,
            value,
        })
    }
}
