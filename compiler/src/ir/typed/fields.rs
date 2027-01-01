//! Field operations share their receiver and layout, never a second read tree.
use super::*;
use Bytecode::*;

#[derive(Debug, Clone)]
pub struct FieldRead<X = FitExt, S = ()> {
    pub(crate) field: FieldAccess<X, S>,
    pub(crate) cache: Expansion,
}

#[derive(Debug, Clone)]
pub struct FieldWrite<X = FitExt, S = ()> {
    pub(crate) field: FieldAccess<X, S>,
    pub(crate) value: Box<IR<X>>,
    pub(crate) cache: Expansion,
}

#[derive(Debug, Clone)]
pub struct FieldUpdate<X = FitExt, S = ()> {
    pub(crate) field: FieldAccess<X, S>,
    pub(crate) value: Box<IR<X>>,
    pub(crate) op: crate::rt::LxOp,
    pub(crate) cache: Expansion,
}

impl FieldRead {
    pub fn field(&self) -> &FieldAccess {
        &self.field
    }
}
impl FieldWrite {
    pub fn field(&self) -> &FieldAccess {
        &self.field
    }
    pub fn value(&self) -> &FitIR {
        &self.value
    }
}
impl FieldUpdate {
    pub fn field(&self) -> &FieldAccess {
        &self.field
    }
    pub fn op(&self) -> crate::rt::LxOp {
        self.op
    }
    pub fn value(&self) -> &FitIR {
        &self.value
    }
}

impl<X, S> FieldAccess<X, S> {
    pub(in crate::ir) fn opcode(&self) -> Bytecode {
        if self.cell() {
            ITEMGET
        } else if self.is_var {
            IRLISTR
        } else if matches!(self.l1, L1Ty::Struct(_)) {
            CUT
        } else if self.leaf == ValueTy::U8 {
            BYTE
        } else {
            cast_opcode(self.leaf).unwrap_or(CTO)
        }
    }

    fn cell(&self) -> bool {
        matches!(self.base_kind, FieldBaseKind::RefItem(_))
    }
}
impl FieldAccess {
    pub(in crate::ir) fn print(&self, f: &fitsh_view::lang::Formater<'_, FitExt>) -> String {
        let base = match self.base_kind {
            FieldBaseKind::Slot(slot) => f.slot_name_display(slot),
            FieldBaseKind::ItemGet => {
                let n = self.base.as_double().expect("validated ITEMGET");
                format!("{}[{}]", f.print_inline(&n.subx), f.print_inline(&n.suby))
            }
            _ => f.print_inline(&self.base),
        };
        let path = self
            .path
            .iter()
            .map(|n| crate::lang::escape_ident_name(n))
            .collect::<Vec<_>>()
            .join(".");
        format!("{}{base}.{path}", f.line_prefix())
    }

    fn item(&self) -> bool {
        !matches!(self.base_kind, FieldBaseKind::Slot(_))
    }

    fn address<'a>(&'a self, subs: &mut Vec<Box<Template<'a>>>, update: bool) {
        match self.base_kind {
            FieldBaseKind::ItemGet => {
                let n = self.base.as_double().expect("validated ITEMGET");
                subs.extend([input(&n.subx), input(&n.suby)]);
            }
            FieldBaseKind::RefItem(index) | FieldBaseKind::RefNested { ref_idx: index } => {
                subs.extend([input(&self.base), wire::push_num(index as u128)])
            }
            FieldBaseKind::Slot(slot) => subs.push(get(slot)),
            FieldBaseKind::Opaque => unreachable!("validated field assignment"),
        }
        if self.item() && (!self.cell() || update) {
            subs.extend([push_stack_p1(DUPN, 2), push_stack(ITEMGET)]);
        }
        if !self.cell() {
            subs.push(wire::push_num(self.off as u128));
        }
    }
    fn store<'a>(&self, mut subs: Vec<Box<Template<'a>>>) -> Box<Template<'a>> {
        if !self.cell() {
            subs.push(push_stack(BUFSET));
        }
        if let FieldBaseKind::Slot(slot) = self.base_kind {
            subs.push(put(slot));
        } else {
            subs.extend([push_stack(ITEMSET), wire::push_inst(POP)]);
        }
        sequence(IRLIST, subs)
    }
}

fn get<'a>(slot: u8) -> Box<Template<'a>> {
    wire::push_local_get(slot, String::new())
}
fn put<'a>(slot: u8) -> Box<Template<'a>> {
    push_stack_p1(PUT, slot)
}

impl Expand {
    /// A length byte belongs to each frame. The total is bounded by 255, so
    /// the cursor can use u8 arithmetic throughout both reads and writes.
    fn cursor<'a>(
        &mut self,
        subs: &mut Vec<Box<Template<'a>>>,
        buf: u8,
        head: u16,
        index: u16,
    ) -> u8 {
        let cur = self.temp();
        let len = self.temp();
        subs.extend([wire::push_num(head as u128), put(cur)]);
        for _ in 0..index {
            subs.extend([
                get(buf),
                get(cur),
                push_stack(BYTE),
                put(len),
                get(cur),
                wire::push_num(1),
                push_stack(ADD),
                get(len),
                push_stack(ADD),
                put(cur),
            ]);
        }
        cur
    }

    pub(super) fn field_read<'a>(&mut self, field: &'a FieldAccess) -> Box<Template<'a>> {
        let base = match field.base_kind {
            FieldBaseKind::RefItem(idx) | FieldBaseKind::RefNested { ref_idx: idx } => {
                IR::boxed_from(wire::IRNodeDouble {
                    inst: ITEMGET,
                    subx: input(&field.base),
                    suby: wire::push_num(idx as u128),
                })
            }
            _ => input(&field.base),
        };
        if field.cell() {
            return base;
        }
        if field.is_var {
            return self.frame_read(base, field.len, field.off);
        }
        let off = wire::push_num(field.off as u128);
        if matches!(field.leaf, ValueTy::U8 | ValueTy::Bool) {
            let byte = IR::boxed_from(wire::IRNodeDouble {
                inst: BYTE,
                subx: base,
                suby: off,
            });
            return if field.leaf == ValueTy::Bool {
                push_single_p1(CTO, ValueTy::Bool as u8, byte)
            } else {
                byte
            };
        }
        let cut = IR::boxed_from(wire::IRNodeTriple {
            inst: CUT,
            subx: base,
            suby: off,
            subz: wire::push_num(field.len as u128),
        });
        if matches!(field.l1, L1Ty::Struct(_)) {
            return cut;
        }
        match cast_opcode(field.leaf) {
            Some(inst) => push_single(inst, cut),
            None => push_single_p1(CTO, field.leaf as u8, cut),
        }
    }

    fn frame_read<'a>(
        &mut self,
        base: Box<Template<'a>>,
        head: u16,
        index: u16,
    ) -> Box<Template<'a>> {
        let buf = self.temp();
        let len = self.temp();
        let mut subs = vec![base, push_stack(DUP), put(buf)];
        if index == 0 {
            let head = head as u128;
            subs.extend([
                get(buf),
                wire::push_num(head),
                push_stack(BYTE),
                put(len),
                get(buf),
                wire::push_num(head + 1),
            ]);
        } else {
            let cur = self.cursor(&mut subs, buf, head, index);
            subs.extend([
                get(buf),
                get(cur),
                push_stack(BYTE),
                put(len),
                get(buf),
                get(cur),
                wire::push_num(1),
                push_stack(ADD),
            ]);
        }
        // Remove the saved receiver underneath the result.
        subs.extend([
            get(len),
            push_stack(CUT),
            push_stack(CBYTES),
            push_stack_p1(ROLL, 1),
            wire::push_inst(POP),
        ]);
        sequence(IRLISTR, subs)
    }

    pub(super) fn field_write<'a>(&mut self, write: &'a FieldWrite) -> Box<Template<'a>> {
        let field = &write.field;
        if field.is_var {
            return match field.base_kind {
                FieldBaseKind::Slot(slot) => self.frame_write(slot, write),
                FieldBaseKind::ItemGet => {
                    let n = field.base.as_double().expect("validated ITEMGET");
                    let (receiver, index) = (&n.subx, &n.suby);
                    let coll = self.temp();
                    let idx = self.temp();
                    let buf = self.temp();
                    sequence(
                        IRLIST,
                        vec![
                            input(receiver),
                            put(coll),
                            input(index),
                            put(idx),
                            get(coll),
                            get(idx),
                            push_stack(ITEMGET),
                            put(buf),
                            self.frame_write(buf, write),
                            get(coll),
                            get(idx),
                            get(buf),
                            push_stack(ITEMSET),
                            wire::push_inst(POP),
                        ],
                    )
                }
                _ => unreachable!("validated variable field assignment"),
            };
        }
        let mut subs = Vec::new();
        field.address(&mut subs, false);
        subs.push(input(&write.value));
        field.store(subs)
    }

    pub(super) fn field_update<'a>(&mut self, update: &'a FieldUpdate) -> Box<Template<'a>> {
        let field = &update.field;
        // Evaluate the RHS before either the receiver or the index.
        let mut subs = vec![input(&update.value)];
        field.address(&mut subs, true);
        if !field.cell() {
            subs.push(push_stack_p1(DUPN, 2));
            if field.leaf == ValueTy::U8 {
                subs.push(push_stack(BYTE));
            } else {
                let cast = cast_opcode(field.leaf).expect("checked uint field");
                subs.extend([
                    wire::push_num(field.len as u128),
                    push_stack(CUT),
                    push_stack(cast),
                ]);
            }
        }
        subs.extend([
            push_stack_p1(ROLL, if field.item() && !field.cell() { 5 } else { 3 }),
            push_stack(update.op.bytecode()),
        ]);
        field.store(subs)
    }

    fn frame_write<'a>(&mut self, slot: u8, write: &'a FieldWrite) -> Box<Template<'a>> {
        let mut subs = Vec::new();
        let cur = self.cursor(&mut subs, slot, write.field.len, write.field.off);
        let old = self.temp();
        let suffix = self.temp();
        // Replace the old frame and preserve both neighbouring slices.
        subs.extend([
            get(slot),
            get(cur),
            push_stack(BYTE),
            put(old),
            get(slot),
            push_stack(SIZE),
            get(cur),
            wire::push_num(1),
            push_stack(ADD),
            get(old),
            push_stack(ADD),
            push_stack(SUB),
            put(suffix),
            input(&write.value),
        ]);
        frame_bytes(&mut subs);
        subs.extend([
            get(slot),
            get(cur),
            wire::push_num(1),
            push_stack(ADD),
            get(old),
            push_stack(ADD),
            get(suffix),
            push_stack(CUT),
            push_stack(CAT),
            get(slot),
            wire::push_num(0),
            get(cur),
            push_stack(CUT),
            push_stack_p1(ROLL, 1),
            push_stack(CAT),
            put(slot),
        ]);
        sequence(IRLIST, subs)
    }
}
