//! A prepared unit owns the loader's source table and selected flavor streams.
//! A dual scan exposes the debug declarations followed by release declarations.
//! Remember both boundaries because hand-built inputs may carry no spans.
use super::*;
use crate::rt::{Token, TokenSpan};
use debug_flavor::{FlavorInfo, strip_stream};

pub struct CompilationUnit {
    pub(super) hosts: vmwire::catalog::HostInterface,
    declarations: std::cell::OnceCell<super::super::collect::DeclarationIndex>,
    pub(super) index: std::cell::OnceCell<super::super::collect::StructScan>,
    pub(super) files: Vec<String>,
    pub(super) file_lines: Vec<Vec<String>>,
    pub(super) tokens: Vec<Token>,
    pub(super) spans: Vec<TokenSpan>,
    pub(super) only: Option<Flavor>,
    pub(super) header_checks_enabled: bool,
    pub(super) first_info: FlavorInfo,
    pub(super) second: Option<(usize, usize)>,
}

impl CompilationUnit {
    pub fn with_hosts(mut self, target: vmwire::catalog::HostInterface) -> Self {
        self.hosts = target;
        self
    }

    pub fn prepare(file: Option<&str>, loaded: LoadedCompile) -> Ret<Self> {
        let LoadedCompile {
            files,
            file_lines,
            tokens: raw,
            spans: positions,
            only,
            header_checks_enabled,
        } = loaded;
        let (mut tokens, mut spans, first_info) = strip_stream(
            &raw,
            &positions,
            only.unwrap_or(Flavor::Debug),
            file,
            &files,
        )?;
        let second = if only.is_none() && first_info.markers_present {
            let (release, rs, _) = strip_stream(&raw, &positions, Flavor::Release, file, &files)?;
            let cut = (tokens.len(), spans.len());
            tokens.extend(release);
            spans.extend(rs);
            Some(cut)
        } else {
            None
        };
        Ok(Self {
            hosts: Default::default(),
            declarations: Default::default(),
            index: Default::default(),
            files,
            file_lines,
            tokens,
            spans,
            only,
            header_checks_enabled,
            first_info,
            second,
        })
    }
    /// Avoid scanning all declarations again for each kernel. Delay the scan
    /// until a source kernel needs it, preserving resolution error order.
    pub fn kernel_env(
        &self,
        name: &str,
        guard: crate::lang::syntax::GuardLevel,
    ) -> Ret<super::super::compile_body::StructEnv> {
        let index = match self.index.get() {
            Some(index) => index,
            None => {
                let mut index = super::super::collect::scan_unit_structs(&self.tokens)?;
                if let Some((cut, _)) = self.second {
                    // The two streams describe the same file scope. Only one
                    // copy of its declarations belongs in a kernel environment.
                    index.file_decls.retain(|decl| decl.at < cut);
                }
                self.index.get_or_init(|| index)
            }
        };
        super::super::parse_top::indexed_kernel_env(&self.tokens, index, name, guard)
    }
    fn declarations(&self) -> &super::super::collect::DeclarationIndex {
        self.declarations
            .get_or_init(|| super::super::collect::DeclarationIndex::new(&self.tokens))
    }
    pub fn bodyless_functions(&self) -> Ret<Vec<super::super::BodylessFunc>> {
        self.declarations()
            .bodyless_functions(&self.tokens, &self.spans)
    }
    pub fn calc_requests(&self) -> Ret<Vec<super::super::CalcRequest>> {
        self.declarations().calc_requests(&self.tokens, &self.spans)
    }
    pub fn stream(&self) -> (&[Token], &[TokenSpan]) {
        (&self.tokens, &self.spans)
    }
}

/// Test units accept test-only files and unresolved addresses. A contract
/// template can use placeholder addresses without accepting test-only files.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnitMode {
    Contract,
    ContractWithPlaceholders,
    Tests,
}
impl UnitMode {
    pub fn select(tests_only_allowed: bool, placeholders: bool) -> Self {
        if tests_only_allowed {
            Self::Tests
        } else if placeholders {
            Self::ContractWithPlaceholders
        } else {
            Self::Contract
        }
    }
}

pub struct UnitInputs<'a> {
    pub file: Option<&'a str>,
    pub code: &'a str,
    pub external_rv64im: &'a [(&'a str, Vec<u8>)],
    pub external_bodies: &'a [ExternalBody],
    pub external_headers: &'a [ExternalHeader],
    pub addr_overrides: &'a [(String, field::Address)],
    pub const_overrides: &'a [(String, ConstOverride)],
    pub guard_level: crate::lang::syntax::GuardLevel,
    pub assert_lines: bool,
    pub require_as_assert: bool,
    pub mode: UnitMode,
    pub placeholder_missing_consts: bool,
}
