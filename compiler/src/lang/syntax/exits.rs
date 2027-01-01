//! Syntactic exits needed before a function is lowered. An earlier LEAVE
//! can bypass a terminal tail and resume after an enclosing block. The
//! emitter still checks target validity, arity, stack and byte ranges.

use super::*;

#[derive(Default)]
pub(super) struct Exits<'a> {
    next: bool,
    leaves: Vec<(u8, Option<&'a FitIR>)>,
    loop_control: bool,
    frame_exit: bool,
    splice_return: bool,
}

impl<'a> Exits<'a> {
    fn normal() -> Self {
        Self {
            next: true,
            ..Self::default()
        }
    }

    fn merge(&mut self, other: Self) {
        self.next |= other.next;
        self.loop_control |= other.loop_control;
        self.frame_exit |= other.frame_exit;
        self.splice_return |= other.splice_return;
        self.leaves.extend(other.leaves);
    }

    /// Only an ordinary completion reaches the next operation.
    fn then(&mut self, next: impl FnOnce() -> Self) {
        if self.next {
            self.next = false;
            self.merge(next());
        }
    }

    fn block(mut self) -> Self {
        self.leaves.retain_mut(|(depth, _)| {
            if *depth == 0 {
                self.next = true;
                false
            } else {
                *depth -= 1;
                true
            }
        });
        self
    }

    fn sequence(items: &'a [Box<FitIR>], tail: bool) -> Self {
        let mut exits = Self::normal();
        for (i, item) in items.iter().enumerate() {
            if !exits.next {
                break;
            }
            exits.then(|| Self::visit(item, tail && i + 1 == items.len()));
        }
        exits
    }

    fn visit(node: &'a FitIR, tail: bool) -> Self {
        use Bytecode::*;
        if let Some(arr) = node.as_array() {
            let exits = Self::sequence(&arr.subs, tail);
            return if matches!(arr.inst, IRBLOCK | IRBLOCKR) {
                exits.block()
            } else {
                exits
            };
        }
        if let Some(branch) = node.as_triple()
            && matches!(branch.inst, IRIF | IRIFR)
        {
            let mut exits = Self::visit(&branch.subx, false);
            exits.then(|| {
                let mut arms = Self::visit(&branch.suby, tail);
                arms.merge(Self::visit(&branch.subz, tail));
                arms
            });
            return exits;
        }
        if let Some(loop_) = node.as_double()
            && loop_.inst == IRWHILE
        {
            let mut exits = Self::visit(&loop_.subx, false);
            exits.then(|| {
                let mut body = Self::visit(&loop_.suby, false);
                body.next = true; // the condition may be false initially
                body.loop_control = false;
                body
            });
            return exits;
        }
        if let Some(w) = node.as_wrap_one() {
            return Self::visit(&w.node, tail);
        }
        if let Some(body) = node.as_splice_body() {
            let mut exits = Self::sequence(&body.subs, true).block();
            if body.result_slot().is_some() {
                exits = exits.block();
            }
            // A return from a nested splice continues in its caller.
            exits.next |= exits.splice_return;
            exits.splice_return = false;
            return exits;
        }
        let mut exits = Self::normal();
        for input in node.inputs() {
            exits.then(|| Self::visit(input, false));
        }
        if !exits.next {
            return exits;
        }
        if let FitIR::IRLEAVE { depth, value } = node {
            exits.next = false;
            exits.leaves.push((*depth, value.as_deref()));
        } else if node.as_splice_ret().is_some_and(|r| r.early || tail) {
            exits.next = false;
            exits.splice_return = true;
        } else if matches!(node.opcode(), Some(RET | END | ERR | ABT | CODE_CALL)) {
            exits.next = false;
            exits.frame_exit = true;
        } else if matches!(node.opcode(), Some(IRBREAK | IRCONTINUE)) {
            exits.next = false;
            exits.loop_control = true;
        }
        exits
    }

    /// Leave and loop edges can still reach a successor in this frame.
    /// Keep syntactically required value tails after them.
    pub(super) fn terminates(node: &'a FitIR) -> bool {
        let exits = Self::visit(node, true);
        !exits.next && !exits.loop_control && exits.leaves.is_empty()
    }

    /// An outward LEAVE has already sent its slot state to its target.
    /// Loop edges still participate in the loop's conservative type join.
    pub(super) fn bypasses_join(node: &'a FitIR) -> bool {
        let exits = Self::visit(node, true);
        !exits.next && !exits.loop_control
    }

    /// A value-carrying inline exit can avoid a result slot only when
    /// every path through the tail returns from this same splice.
    pub(super) fn returns_from_splice(node: &'a FitIR) -> bool {
        let exits = Self::visit(node, true);
        exits.splice_return
            && !exits.frame_exit
            && !exits.next
            && !exits.loop_control
            && exits.leaves.is_empty()
    }

    /// A value block with explicit exits takes its result from every
    /// reachable LEAVE to this block and from a reachable normal tail.
    pub(super) fn block_result(
        items: &'a [Box<FitIR>],
        ty: impl Fn(&FitIR) -> L1Ty,
    ) -> Option<L1Ty> {
        let flow = Self::sequence(items, true);
        let mut values = flow.leaves.into_iter().filter_map(
            |(depth, value)| {
                if depth == 0 { value } else { None }
            },
        );
        let first = ty(values.next()?);
        let tail = items.last().filter(|_| flow.next).map(Box::as_ref);
        if values.chain(tail).all(|value| first.exact_eq(&ty(value))) {
            Some(first)
        } else {
            Some(L1Ty::Dynamic)
        }
    }
}

impl Syntax {
    /// Carry the state at LEAVE to the continuation of its actual target.
    /// A declaration inside any exited block is dead there, even if a
    /// later declaration happens to use its physical slot.
    pub(super) fn record_leave(&mut self, depth: u8) {
        let Some(index) = self.scopes.len().checked_sub(1 + usize::from(depth)) else {
            // Exact target checks belong to the lowered VM program.
            return;
        };
        let mut state = match &self.scopes[index].leaves {
            Some(previous) => self.join_slot_tys(previous, &self.slot_tys),
            None => self.slot_tys.clone(),
        };
        for scope in &self.scopes[index..] {
            for (_, idx) in &scope.bound {
                state.remove(idx);
            }
        }
        self.scopes[index].leaves = Some(state);
    }

    pub(super) fn join_leaves(&mut self, items: &[Box<FitIR>], inline: bool) {
        let Some(leaves) = self.scopes.last_mut().and_then(|s| s.leaves.take()) else {
            return;
        };
        let exits = Exits::sequence(items, true);
        self.slot_tys = if exits.next || exits.loop_control || (inline && exits.splice_return) {
            self.join_slot_tys(&self.slot_tys, &leaves)
        } else {
            leaves
        };
    }
}
