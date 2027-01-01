//! Compiler-only bookkeeping for named constants and assertion locations.

#[cfg(any(feature = "compiler", test))]
use super::Mapping;
#[cfg(any(feature = "syntax", test))]
use super::Origin;
#[cfg(any(feature = "compiler", test))]
use crate::rt::{Bytecode, ItrErr, ItrErrCode, VmrtRes};
use std::collections::{BTreeMap, BTreeSet};

/// One named-constant reference in final function byte coordinates.
#[derive(Debug, Clone)]
pub struct C9Region {
    pub name: std::sync::Arc<str>,
    pub start: usize,
    pub end: usize,
}

/// Counts come from the finalized semantic tree. Non-bytecode targets
/// retain this independent tally without acquiring any byte regions.
#[derive(Debug, Clone, Default)]
pub struct C9BodyRecord {
    /// Actual occurrences after macro expansion, including immediates.
    pub ref_counts: BTreeMap<String, usize>,
    /// The subset baked into an instruction. These have no patch region.
    pub imm_retires: BTreeMap<String, usize>,
    /// Compile-time dependencies whose consuming expression was removed.
    pub erased_refs: BTreeSet<String>,
    pub regions: Vec<C9Region>,
}

/// Source location of an assertion instruction in the emitted function body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssertSite {
    /// Zero-based byte offset of the opcode, relative to the function body.
    pub pc: usize,
    pub span: crate::rt::TokenSpan,
}

impl C9BodyRecord {
    /// Project a completed body onto the constants offered by its compile
    /// unit. Local declarations still participate in the full source map
    /// and in bytecode reconciliation, but cannot create template slots.
    #[cfg(feature = "compiler")]
    pub(crate) fn retain_constants(&mut self, keep: impl Fn(&str) -> bool) {
        self.ref_counts.retain(|name, _| keep(name));
        self.imm_retires.retain(|name, _| keep(name));
        self.erased_refs.retain(|name| keep(name));
        self.regions.retain(|region| keep(&region.name));
    }

    /// Called exactly where the parser intentionally discards an expression.
    /// Re-parsing, or an unused template, cannot create a physical region.
    #[cfg(feature = "syntax")]
    pub(crate) fn record_erased(&mut self, node: &super::draft::FitIR) {
        use super::draft::FitAccess;
        if let Some(c) = node.as_const_ref() {
            self.erased_refs.insert(c.name.to_string());
        }
        if let Some(consumer) = node.as_operand_facts() {
            self.erased_refs
                .extend(consumer.uses.iter().map(|i| i.name.to_string()));
        }
        for input in node.inputs() {
            self.record_erased(input);
        }
    }

    #[cfg(feature = "syntax")]
    pub(super) fn recount(&mut self, origins: &[super::SourceOrigin]) {
        self.ref_counts.clear();
        self.imm_retires.clear();
        for mark in origins {
            let name = match &mark.source {
                Origin::Constant(name) => name,
                Origin::Immediate { name, .. } => {
                    *self.imm_retires.entry(name.to_string()).or_default() += 1;
                    name
                }
                _ => continue,
            };
            *self.ref_counts.entry(name.to_string()).or_default() += 1;
        }
    }

    /// Consume one bytecode emission in final offset order. Reconcile all
    /// names here, including a single lost use that yielded no region at all.
    #[cfg(any(feature = "compiler", test))]
    pub(crate) fn finish(
        mut self,
        code: &[u8],
        map: Vec<Mapping>,
    ) -> VmrtRes<(Self, Vec<AssertSite>)> {
        fn fail(message: &str) -> ItrErr {
            ItrErr::new(ItrErrCode::CompileError, message)
        }
        let mut sites = vec![];
        let mut emitted = BTreeMap::<_, usize>::new();
        let mut consumed = BTreeMap::<_, usize>::new();
        let mut end = 0;
        for item in map {
            if item.bytes.start > item.bytes.end
                || (item.bytes.is_empty() && !matches!(item.source, Origin::Inline(_)))
                || item.bytes.end > code.len()
            {
                return Err(fail("source region outside emitted code"));
            }
            match item.source {
                Origin::Constant(name) => {
                    if item.bytes.start < end {
                        return Err(fail("overlapping constant regions"));
                    }
                    end = item.bytes.end;
                    *emitted.entry(name.to_string()).or_default() += 1;
                    self.regions.push(C9Region {
                        name,
                        start: item.bytes.start,
                        end,
                    });
                }
                Origin::Immediate { name, .. } => {
                    *emitted.entry(name.to_string()).or_default() += 1;
                    *consumed.entry(name.to_string()).or_default() += 1;
                }
                Origin::Assertion(span) => {
                    let pc = item.bytes.end - 1;
                    if code[pc] != Bytecode::REQ as u8 {
                        return Err(fail("assertion does not end at REQ"));
                    }
                    sites.push(AssertSite { pc, span });
                }
                Origin::Inline(_) | Origin::Field { .. } => {}
            }
        }
        if emitted != self.ref_counts || consumed != self.imm_retires {
            return Err(fail(
                "constant reference-count reconciliation failed at emission",
            ));
        }
        Ok((self, sites))
    }
}
