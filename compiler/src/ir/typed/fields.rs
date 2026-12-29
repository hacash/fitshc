//! A field place owns its receiver and index exactly once. Lowering distinguishes
//! direct reference cells from slices inside value structs and list items.
use super::*;
use Bytecode::*;

#[derive(Debug)]
pub struct FrameRead {
    pub base: Box<FitIR>,
    pub head: u16,
    pub index: u16,
}

#[derive(Debug)]
pub enum FieldPlace {
    Slot(u8),
    Item {
        receiver: Box<FitIR>,
        index: Box<FitIR>,
    },
    Reference {
        receiver: Box<FitIR>,
        index: u8,
        nested: bool,
    },
}

#[derive(Debug)]
pub struct FieldWrite {
    pub place: FieldPlace,
    pub span: Option<crate::rt::TokenSpan>,
    pub path: Vec<String>,
    pub off: u16,
    pub len: u16,
    pub variable: bool,
    pub leaf: ValueTy,
    pub operator: Option<crate::rt::LxOp>,
    pub value: Box<FitIR>,
}

impl FieldWrite {
    pub(in crate::ir) fn print(&self, f: &fitsh_view::lang::Formater<'_, FitExt>) -> String {
        let base = match &self.place {
            FieldPlace::Slot(slot) => f.slot_name_display(*slot),
            FieldPlace::Reference { receiver, .. } => f.print_inline(receiver),
            FieldPlace::Item { receiver, index } => {
                format!("{}[{}]", f.print_inline(receiver), f.print_inline(index))
            }
        };
        let path = self
            .path
            .iter()
            .map(|n| crate::lang::escape_ident_name(n))
            .collect::<Vec<_>>()
            .join(".");
        let op = self.operator.map(|op| op.symbol()).unwrap_or("=");
        format!(
            "{}{base}.{path} {op} {}",
            f.line_prefix(),
            f.print_inline(&self.value)
        )
    }
}

fn param(inst: Bytecode, para: u8) -> Box<FitIR> {
    boxed(IRNodeParam1 {
        hrtv: true,
        inst,
        para,
        text: String::new(),
    })
}
fn get(slot: u8) -> Box<FitIR> {
    push_local_get(slot, String::new())
}
fn put(slot: u8) -> Box<FitIR> {
    push_single_p1(PUT, slot, push_empty())
}

impl Expand {
    /// A length byte belongs to each frame. The total is bounded by 255, so
    /// the cursor can use u8 arithmetic throughout both reads and writes.
    fn cursor(&mut self, subs: &mut Vec<Box<FitIR>>, buf: u8, head: u16, index: u16) -> u8 {
        let cur = self.temp();
        let len = self.temp();
        subs.extend([push_num(head as u128), put(cur)]);
        for _ in 0..index {
            subs.extend([
                get(buf),
                get(cur),
                push_inst(BYTE),
                put(len),
                get(cur),
                push_num(1),
                push_inst(ADD),
                get(len),
                push_inst(ADD),
                put(cur),
            ]);
        }
        cur
    }

    pub(super) fn frame_read(&mut self, read: &FrameRead) -> Box<FitIR> {
        let buf = self.temp();
        let len = self.temp();
        let mut subs = vec![read.base.clone(), push_inst(DUP), put(buf)];
        if read.index == 0 {
            let head = read.head as u128;
            subs.extend([
                get(buf),
                push_num(head),
                push_inst(BYTE),
                put(len),
                get(buf),
                push_num(head + 1),
            ]);
        } else {
            let cur = self.cursor(&mut subs, buf, read.head, read.index);
            subs.extend([
                get(buf),
                get(cur),
                push_inst(BYTE),
                put(len),
                get(buf),
                get(cur),
                push_num(1),
                push_inst(ADD),
            ]);
        }
        // Remove the saved receiver underneath the result.
        subs.extend([
            get(len),
            push_inst(CUT),
            push_single(CBYTES, push_empty()),
            param(ROLL, 1),
            push_inst_noret(POP),
        ]);
        sequence(subs)
    }

    pub(super) fn field_write(&mut self, write: &FieldWrite) -> Box<FitIR> {
        if write.variable {
            return match &write.place {
                FieldPlace::Slot(slot) => self.frame_write(*slot, write),
                FieldPlace::Item { receiver, index } => {
                    let coll = self.temp();
                    let idx = self.temp();
                    let buf = self.temp();
                    sequence(vec![
                        receiver.clone(),
                        put(coll),
                        index.clone(),
                        put(idx),
                        get(coll),
                        get(idx),
                        push_inst(ITEMGET),
                        put(buf),
                        self.frame_write(buf, write),
                        get(coll),
                        get(idx),
                        get(buf),
                        push_inst(ITEMSET),
                        push_inst_noret(POP),
                    ])
                }
                FieldPlace::Reference { .. } => {
                    unreachable!("reference cells store bytes directly")
                }
            };
        }
        let mut subs = Vec::new();
        // Compound updates evaluate the RHS before either receiver or index.
        if write.operator.is_some() {
            subs.push(write.value.clone());
        }
        let cell = matches!(write.place, FieldPlace::Reference { nested: false, .. });
        let item = !matches!(write.place, FieldPlace::Slot(_));
        match &write.place {
            FieldPlace::Item { receiver, index } => subs.extend([receiver.clone(), index.clone()]),
            FieldPlace::Reference {
                receiver, index, ..
            } => subs.extend([receiver.clone(), push_num(*index as u128)]),
            FieldPlace::Slot(slot) => subs.push(get(*slot)),
        }
        if item && (!cell || write.operator.is_some()) {
            subs.extend([param(DUPN, 2), push_inst(ITEMGET)]);
        }
        if !cell {
            subs.push(push_num(write.off as u128));
        }
        if let Some(op) = write.operator {
            if !cell {
                subs.push(param(DUPN, 2));
                if write.leaf == ValueTy::U8 {
                    subs.push(push_inst(BYTE));
                } else {
                    let cast = cast_opcode(write.leaf).expect("checked uint field");
                    subs.extend([
                        push_num(write.len as u128),
                        push_inst(CUT),
                        push_single(cast, push_empty()),
                    ]);
                }
            }
            // The item receiver/index are held below the buffer and offset.
            subs.extend([
                param(ROLL, if item && !cell { 5 } else { 3 }),
                push_inst(op.bytecode()),
            ]);
        } else {
            subs.push(write.value.clone());
        }
        if !cell {
            subs.push(push_inst(BUFSET));
        }
        if let FieldPlace::Slot(slot) = write.place {
            subs.push(put(slot));
        } else {
            subs.extend([push_inst(ITEMSET), push_inst_noret(POP)]);
        }
        sequence(subs)
    }

    fn frame_write(&mut self, slot: u8, write: &FieldWrite) -> Box<FitIR> {
        let mut subs = Vec::new();
        let cur = self.cursor(&mut subs, slot, write.len, write.off);
        let old = self.temp();
        let suffix = self.temp();
        // Replace the old frame and preserve both neighbouring slices.
        subs.extend([
            get(slot),
            get(cur),
            push_inst(BYTE),
            put(old),
            get(slot),
            push_single(SIZE, push_empty()),
            get(cur),
            push_num(1),
            push_inst(ADD),
            get(old),
            push_inst(ADD),
            push_inst(SUB),
            put(suffix),
            write.value.clone(),
        ]);
        frame_bytes(&mut subs);
        subs.extend([
            get(slot),
            get(cur),
            push_num(1),
            push_inst(ADD),
            get(old),
            push_inst(ADD),
            get(suffix),
            push_inst(CUT),
            push_inst(CAT),
            get(slot),
            push_num(0),
            get(cur),
            push_inst(CUT),
            param(ROLL, 1),
            push_inst(CAT),
            put(slot),
        ]);
        sequence(subs)
    }
}
