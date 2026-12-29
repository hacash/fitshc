//! Compiler-only bookkeeping for named constants and assertion locations.

#[cfg(any(feature = "compiler", test))]
use super::{Mapping, Origin};
#[cfg(any(feature = "compiler", test))]
use crate::rt::{Bytecode, ItrErr, ItrErrCode, VmrtRes};

/// One named-constant reference in final function byte coordinates.
#[derive(Debug, Clone)]
pub struct C9Region {
    pub name: std::sync::Arc<str>,
    pub start: usize,
    pub end: usize,
}

/// A single body's reference counts and final byte ranges. The parser owns
/// the counts until the body is compiled. Non-bytecode targets keep counts
/// but never acquire regions.
#[derive(Debug, Clone, Default)]
pub struct C9BodyRecord {
    /// Per-constant parse-time reference count of this body (the front-end
    /// tally; every `resolve_symbol` const resolution counts once, splice
    /// re-parses of an inline body count again — matching the per-splice
    /// region emission).
    pub ref_counts: std::collections::BTreeMap<String, usize>,
    /// References baked into another instruction as immediate operands.
    /// These have no region and are excluded from reconciliation.
    pub imm_retires: std::collections::BTreeMap<String, usize>,
    /// Emitted regions in the body's final code coordinates.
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
    #[cfg(feature = "syntax")]
    pub(crate) fn note(&mut self, name: &str) {
        *self.ref_counts.entry(name.to_owned()).or_default() += 1;
    }

    #[cfg(feature = "syntax")]
    pub(crate) fn retire(&mut self, name: &str) {
        *self.imm_retires.entry(name.to_owned()).or_default() += 1;
    }

    /// Consume one emission in final byte order. Discarding a failed result
    /// cannot affect a nested or subsequent compilation.
    #[cfg(any(feature = "compiler", test))]
    pub(crate) fn finish(
        mut self,
        code: &[u8],
        map: Vec<Mapping>,
    ) -> VmrtRes<(Self, Vec<AssertSite>)> {
        let mut sites = vec![];
        for item in map {
            match item.source {
                Origin::Constant(name) => self.regions.push(C9Region {
                    name,
                    start: item.bytes.start,
                    end: item.bytes.end,
                }),
                Origin::Assertion(span) => {
                    let pc = item
                        .bytes
                        .end
                        .checked_sub(1)
                        .filter(|&i| code.get(i) == Some(&(Bytecode::REQ as u8)))
                        .ok_or_else(|| {
                            ItrErr::new(ItrErrCode::CompileError, "assertion does not end at REQ")
                        })?;
                    sites.push(AssertSite { pc, span });
                }
                Origin::Inline(_) | Origin::Field { .. } => {}
            }
        }
        Ok((self, sites))
    }
}
