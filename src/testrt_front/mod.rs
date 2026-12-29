//! Prepare test sections for the development chain.
//!
//! Parsing merges includes and collects accounts, deploys, constants and
//! functions. Resolution assigns names and roles, then plans deployment in
//! dependency order. The prepared section holds its initial state, ordered
//! deploy steps, nonce counters, test roots and transaction templates.
//!
//! A `main.name(...)` reference identifies a transaction template. Inline
//! helpers can participate in either compilation unit. Remaining functions
//! are test roots and must take no parameters.
//!
//! Roots use library slots 254 and 255 for `test` and `main`. Contract names
//! in a root denote addresses. The template can call contracts, with the
//! submitter at slot zero and referenced addresses deduplicated in first-use
//! order. At submission, the host prepends the arguments to the template.

use hvm_address::VmPolicyExt as _;
mod compose;
mod parse;
mod resolve;

// Public surface — the paths the pre-split file exposed stay identical
// (`callplan.rs`, `txbuild.rs`, `testrt/*` and `bin/fitshc.rs` link through
// here; the impls live in the stage submodules).
pub use compose::{
    CallPrelude, CallRunPolicy, execute_prelude, prepare_call_prelude, prepare_call_prelude_ex,
    prepare_file, prepare_file_in_flavor,
};
pub use resolve::with_prefix;
pub(crate) use resolve::{
    BackfillScope, compile_deploy_source, resolve_deploy_source, resolve_deploy_source_in,
};

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use crate::vm::fitshc::call_body::rewrite_asserts;
use crate::vm::fitshc::compile_body::StructEnv;
use crate::vm::fitshc::state::MacroDef;
use crate::vm::lang::{SpliceFn, TokenSpan};
use crate::vm::{FitIR, Token, Value, ValueTy};
use field::{Address, Amount};

use crate::fitshcfg::{self, TomlFlavor};
use crate::runner::AssertMap;
use crate::teststate::StateJson;
use crate::txbuild::Names;

fn debug_toml(
    path: &Path,
    policy: &chain_policy::ChainPolicy,
) -> Result<fitshcfg::FitshToml, String> {
    fitshcfg::load_for_entry_flavor(path, TomlFlavor::Debug, policy)
}

fn release_toml(
    path: &Path,
    policy: &chain_policy::ChainPolicy,
) -> Result<fitshcfg::FitshToml, String> {
    fitshcfg::load_for_entry_flavor(path, TomlFlavor::Release, policy)
}

/// The toml overlay a preparation reads (`fitsh.debug.toml` vs
/// `fitsh.release.toml` overlay — src maps, addr tables, const overrides).
/// The test track compiles under the Debug overlay; `call`/`gas`
/// run the Release overlay with release artifacts.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Overlay {
    Debug,
    Release,
}

impl Overlay {
    fn toml(
        self,
        path: &Path,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<fitshcfg::FitshToml, String> {
        match self {
            Overlay::Debug => debug_toml(path, policy),
            Overlay::Release => release_toml(path, policy),
        }
    }
}

fn test_cfg(
    toml: &fitshcfg::FitshToml,
    debug_flavor: bool,
    assert_lines: bool,
    require_as_assert: bool,
    // C4 / C7: the run's guard level — EVERY compile the track does
    // (entry file, deployed sources, runtime `test.deploy`) shares it, and
    // the compile memoization keys it (levels are policy: the same source
    // at different levels is a different artifact).
    guard_level: crate::vm::lang::syntax::GuardLevel,
    // The EFFECTIVE const override chain (PLAN §value): already merged low →
    // high (fitsh.toml < state.json < CLI) by [`merge_const_overrides`] —
    // not the toml layer alone.
    const_overrides: Vec<(String, crate::vm::fitshc::ConstOverride)>,
) -> Result<crate::BuildConfig, String> {
    Ok(crate::BuildConfig {
        assert_lines,
        require_as_assert,
        guard_level,
        debug_flavor,
        src_map: toml.src.clone(),
        const_overrides,
        ..Default::default()
    })
}

/// CLI-provided run overrides (PLAN §value priority level 4, the highest):
/// `fitshc test|call|gas --addr Name=address` / `--const NAME=VAL`.
#[derive(Default, Clone, Debug)]
pub struct RunOverrides {
    pub addrs: BTreeMap<String, Address>,
    pub consts: Vec<(String, crate::vm::fitshc::ConstOverride)>,
}

impl RunOverrides {
    pub fn is_empty(&self) -> bool {
        self.addrs.is_empty() && self.consts.is_empty()
    }

    /// Parse one `--addr Name=address` CLI argument into this override layer
    /// (CONTRACT addresses only; repeated name replaces).
    pub fn parse_addr_arg(
        &mut self,
        raw: &str,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<(), String> {
        let (name, addr) = raw
            .split_once('=')
            .ok_or("--addr expects Name=address (e.g. --addr LibMath=d6x…)")?;
        let adr = Address::from_readable(addr.trim(), policy.context())
            .map_err(|e| format!("--addr {name}: invalid address '{addr}': {e}"))?;
        if !policy.is_contract(&adr) {
            return Err(format!(
                "--addr {}: address {} must be CONTRACT type",
                name.trim(),
                addr.trim()
            ));
        }
        self.addrs.insert(name.trim().to_string(), adr);
        Ok(())
    }

    /// Parse one `--const NAME=VAL` CLI argument into this override layer
    /// through the unified literal grammar (repeated name replaces).
    pub fn parse_const_arg(
        &mut self,
        raw: &str,
        policy: &chain_policy::ChainPolicy,
    ) -> Result<(), String> {
        let (name, val) = raw
            .split_once('=')
            .ok_or("--const expects NAME=VAL (e.g. --const FLAG=true, --const K=0x0a0b)")?;
        let key = name.trim();
        let over = fitshcfg::parse_const_scalar(key, val.trim(), policy)
            .map_err(|e| format!("--const: {e}"))?;
        if let Some(slot) = self.consts.iter_mut().find(|(n, _)| n == key) {
            slot.1 = over;
        } else {
            self.consts.push((key.to_string(), over));
        }
        Ok(())
    }
}

/// Fold the const override chain low → high (PLAN §value): the compiler keeps
/// the source initial value as the lowest rung; this merges levels 2–4
/// (layered fitsh.toml < state.json `const`/`addr` contract entries < CLI).
/// Same-name later entries replace earlier ones, so the first-match lookup
/// in the compiler sees exactly one entry per name.
pub(crate) fn merge_const_overrides(
    layers: &[Vec<(String, crate::vm::fitshc::ConstOverride)>],
) -> Vec<(String, crate::vm::fitshc::ConstOverride)> {
    let mut merged: BTreeMap<String, crate::vm::fitshc::ConstOverride> = BTreeMap::new();
    for layer in layers {
        for (n, v) in layer {
            merged.insert(n.clone(), v.clone());
        }
    }
    merged.into_iter().collect()
}

pub use crate::teststate::state_const_layer;

// the slot bands live on the compiler core (`crate::vm::fitshc`);
// this module re-exports them for the test frontend's parse/resolve layers
// and the run backend's redirect mirror.
pub use crate::vm::fitshc::{INJECTED_SLOT_MIN, MAIN_LIB_SLOT, TEST_LIB_SLOT, USER_SLOT_MAX};

// the binding-layer merge is part of the front's public-in-crate
// surface (the run backend records the same tables the planner uses; the
// lockscript lane sinks its burn records into the same run-wide pool).
pub(crate) use resolve::{
    binding_sweep_begin, binding_sweep_report, burn_record_sink, burn_records_drain, merge_bindings,
};

// ---------------------------------------------------------------------------
// Parsed section model (production closed set + function area)
// ---------------------------------------------------------------------------

/// One `deploy <name> = { src: …, by: …, gas_max: …, construct: … }`
/// production (§3.2.2; C6 renamed the gas key to `gas_max` — the bare
/// `gas` spelling is a directed error). The `src` value takes three
/// spellings resolved by resolve.rs' `resolve_deploy_path_rt`: a stem
/// (`"c"` tries `c.fitsh`, then `c.code`), an exact `.fitsh` source, or
/// an exact `.code` artifact (REFACTOR-LIST §3.2, map form). The
/// map carries each key at most once, in any order. (The old positional
/// tuple `(by, gas, construct)` / `("stem", by, …)` is retired.)
#[derive(Debug, Clone)]
struct LockscriptAccountRt {
    name: String,
    script: String,
    consts: Vec<(String, crate::lockscript::InstanceConst)>,
    line: u32,
}

#[derive(Debug)]
struct DeployRt {
    name: String,
    /// The `src` slot's source name (C6: a stem — no extension, may carry
    /// a relative directory — or an exact `.fitsh` source / `.code`
    /// artifact; `resolve_deploy_path_rt` classifies by extension).
    lib_path: Option<String>,
    by: Option<String>,
    /// Golden C6: any integer width rides here; the u8 ceiling failure
    /// happens when the deploy transaction encodes its 1-byte gas field.
    /// (C6: the map key spelling is `gas_max`.)
    gas: Option<u64>,
    construct: Option<Vec<u8>>,
    /// wire-B (plan tasks 8/9): the map's NON-built-in keys are this
    /// unit's brace bindings — the same `KEY: value` grammar as the
    /// lockscript instance map (`account X = Script { .. }`), value faces
    /// account-name / integer / bool / address. Built-in keys (`src` / `by`
    /// / `gas_max` / `construct`) win by match order, so a binding cannot
    /// shadow one; binding names keep their spelling (no case rules). Slot
    /// matching happens at plan time against the template's slot tables: a
    /// name with no slot in the unit is a hard error there.
    bindings: Vec<(String, crate::lockscript::InstanceConst)>,
    line: u32,
}

/// One `lib <name> = <slot>` row of a debug segment's domain table
/// (the top-level `lib name = slot` syntax exists ONLY in debug
/// segments). The slot is stored VERBATIM — call indexes are fixed when a
/// compile unit PROJECTS the table, never at declaration time. The reserved
/// pair is validated at parse: `main` must declare 255, `test` must declare
/// 254, no other name may take 254/255. Other names (user slots 0..=199 or
/// injected 200..=253) are legal table rows that project into the root lib
/// table; unresolved addresses still enter and fault at call time.
#[derive(Debug, Clone)]
struct SectionLibSlot {
    name: String,
    slot: u8,
    line: u32,
}

impl SectionLibSlot {
    /// Whether this row is the segment's `main` binding declaration
    /// (`lib main = 255`).
    fn is_main(&self) -> bool {
        self.name == "main"
    }

    /// Whether this row is the segment's `test` binding declaration
    /// (`lib test = 254`).
    fn is_test(&self) -> bool {
        self.name == "test"
    }
}

/// One `const <name> = <literal>` production. RHS = address / bytes /
/// integer literal; the value rides the IRNode const injection and feeds
/// the section's const-value table (name → concrete `Value`).
struct ConstRt {
    name: String,
    node: Box<FitIR>,
    value: Value,
    line: u32,
}

/// One `function [inline] name(params) [-> T] { .. }` declaration, extracted
/// through the scanner (single source of truth with the splice engine).
struct FuncRt {
    name: String,
    inline: bool,
    params: Vec<(String, ValueTy)>,
    ret_ty: Option<ValueTy>,
    /// sidebands (/D-S20): the struct names behind the
    /// wire types (value form → Bytes, reference form → Compo), parallel
    /// to `params` / `ret_ty`.
    param_structs: Vec<Option<crate::vm::ir::StructRefShape>>,
    ret_struct: Option<crate::vm::ir::StructRefShape>,
    param_containers: Vec<Option<crate::vm::ir::ContainerTypeShape>>,
    ret_container: Option<crate::vm::ir::ContainerTypeShape>,
    /// Macro expansion preserves the invocation site's span. Keep assert
    /// tokens intact until the compilation unit determines their lowering.
    body_tokens: Vec<Token>,
    body_spans: Vec<TokenSpan>,
    line: u32,
}

impl FuncRt {
    /// Transaction templates encode assertion lines directly. Orchestration
    /// roots preserve the tokens so code generation can record each site.
    fn transaction_splice_fn(&self, file: &str) -> Result<SpliceFn, String> {
        let (tokens, spans) = rewrite_asserts(&self.body_tokens, &self.body_spans)
            .map_err(|e| format!("{file}:{}: function '{}': {e}", self.line, self.name))?;
        Ok(self.splice_fn(file, tokens, spans))
    }

    fn root_splice_fn(&self, file: &str) -> SpliceFn {
        self.splice_fn(file, self.body_tokens.clone(), self.body_spans.clone())
    }

    fn splice_fn(&self, file: &str, tokens: Vec<Token>, spans: Vec<TokenSpan>) -> SpliceFn {
        SpliceFn {
            name: self.name.clone(),
            params: self
                .params
                .iter()
                .map(|(n, t)| (n.clone(), Some(*t)))
                .collect(),
            ret_ty: self.ret_ty,
            ret_struct: self.ret_struct.clone(),
            param_structs: self.param_structs.clone(),
            ret_container: self.ret_container.clone(),
            param_containers: self.param_containers.clone(),
            is_inline: self.inline,
            tokens,
            spans,
            file: Some(file.to_string()),
        }
    }
}

/// The advance block-count cap (IA-TESTRT-02, guard-not-truncation like
/// every guard): the `test.advance` / `test.advance_to` hooks accept
/// at most this many empty blocks. The old surface took any `n > 0` up to
/// u64::MAX, which overflowed the driver's `k + 1` height-base arithmetic
/// (debug panic / release abort) or looped gigantic empty-block chains.
/// the prelude `advance` spelling is retired — this cap now lives
/// only on the hook surface, stated verbatim in its error text.
pub const ADVANCE_BLOCKS_MAX: u64 = 1_000_000;

/// One ordered prelude step: the ONLY step is the deploy
/// (a deploy transaction or a silent `.code` load). `account` / `const` are
/// prepare-time name bindings, not steps; the world writes (balance /
/// storage / advance) retired from the declaration area — they ride the
/// `test.*` hooks inside the roots.
#[derive(Debug)]
enum StepRt {
    Deploy(DeployRt),
}

/// One field type of a section `struct` declaration, as written (plan
/// §8.6.5). The parse layer records the SHAPE; the nominal struct identity
/// (schema table, `Point` vs `ref Point` forms) is wiring:
/// TODO: resolve `Named`/`RefNamed` against the segment's struct
/// registry (`scan_unit_structs`), enforce D-S7 field legality (no
/// container/`ref`/tuple fields) at the same point — the parse layer
/// accepts the spellings generically.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SectionFieldTy {
    /// A scalar/wire keyword spelling (`u64`, `bytes`, `list`, ..).
    Scalar(ValueTy),
    /// A value-form struct name (identifier-shaped; raw escapes
    /// included) — wire base `bytes` (/D-S1).
    Named(String),
    /// The reference-form `ref <Name>` type — wire base `list`
    /// (`ValueTy::Compo`).
    RefNamed(String),
}

/// One parsed `struct Name { field: type, .. }` declaration of a debug
/// section , in declaration order. wiring consumed:
/// [`SectionRt::struct_env_for`] resolves the whole section table (value
/// form; a `ref <Name>` field is a directed error — the reference form is
/// the successor phase) and feeds the unit projections' compile state
/// (alongside `consts` in `resolve.rs::compile_maincall_template`
/// / `compose.rs`) so section function bodies can construct and decode the
/// struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SectionStructRt {
    pub(crate) name: String,
    pub(crate) fields: Vec<(String, SectionFieldTy)>,
    pub(crate) line: u32,
}

/// One parsed debug section (the closed production set + function area).
///
/// This struct IS the segment's domain table : top-level
/// functions, `const`, `deploy`, `account` and `lib` rows all land here in
/// source order; `include` completed before the table was built, and
/// `define` macros are collected after include without occupying rows.
/// Call slot indexes are determined when a compile unit projects this table
/// (`compose.rs` / `resolve.rs`), never at declaration time.
pub(crate) struct SectionRt {
    name: String,
    /// File label for diagnostics (the section's own origin path).
    file_label: String,
    /// `struct Name { .. }` declarations  in source order.
    structs: Vec<SectionStructRt>,
    /// `account` declarations in source order. `pass = None` marks a bare
    /// import (`account X`, REFACTOR-LIST §5.1) — the world-layer identity
    /// under that name; `Some` is the RHS declaration/override form.
    accounts: Vec<(String, Option<Vec<u8>>, u32)>,
    /// `lib <name> = <slot>` rows in source order (the segment's slot
    /// declarations; see [`SectionLibSlot`]).
    libs: Vec<SectionLibSlot>,
    lockscripts: Vec<LockscriptAccountRt>,
    /// The ordered prelude steps (deploys only — T2), in source order.
    steps: Vec<StepRt>,
    consts: Vec<ConstRt>,
    functions: Vec<FuncRt>,
    /// Test-domain `define` macro declarations (REFACTOR-LIST decision 2),
    /// in declaration order. One namespace with everything else. C7:
    /// the table rode body compilation until C7 — now the parse layer
    /// expands every function body ONCE through it (before compose.rs's
    /// role scan, reserved-name set = the whole section), and the compile
    /// paths carry no macro table (`compile_body_with_macros` keeps
    /// expansion for the contract domain). The former known boundary
    /// ("macro-expanded call points get no static protection") is retired:
    /// the scans see the expanded tokens.
    macros: Vec<MacroDef>,
    /// Declaration lines of `macros` (parallel, for namespace diagnostics).
    macro_lines: Vec<u32>,
    /// Declaration-layer names in source order (: the merged render
    /// table's second half — REFACTOR-LIST §4.3/merge order).
    decl_order: Vec<String>,
    /// Section body text and its line offset — assert-line text lookup.
    body_text: String,
    body_line_off: u32,
    files: Vec<String>,
    file_lines: Vec<Vec<String>>,
}

impl SectionRt {
    /// M2-core ( value form): this section's struct table as the
    /// compile [`StructEnv`] for one function — the resolved schemas plus
    /// the function's param/return struct shapes as the L1 sideband (the
    /// names `parse_struct_field_ty` / the signature parser recorded behind
    /// the wire types). Framed entry guards stay off: the unit projections
    /// are test-driver entries (the driver enumerates callers and supplies
    /// the argv bytes); the always-on on-chain framing lives on the contract
    /// side (`parse_function` / the abstract hook arm).
    /// The section's struct declarations lowered to the resolver's wire
    /// form (G-13: extracted so the advisory pass below shares it — the
    /// exact same table [`Self::struct_env_for`] resolves).
    fn struct_decls(&self) -> Result<Vec<(String, Vec<crate::vm::ir::StructField>)>, String> {
        let mut decls: Vec<(String, Vec<crate::vm::ir::StructField>)> =
            Vec::with_capacity(self.structs.len());
        for s in &self.structs {
            let mut fields = Vec::with_capacity(s.fields.len());
            for (fname, ty) in &s.fields {
                fields.push(crate::vm::ir::StructField {
                    name: fname.clone(),
                    ty: match ty {
                        SectionFieldTy::Scalar(vt) => crate::vm::ir::StructFieldTy::Scalar(*vt),
                        SectionFieldTy::Named(n) => crate::vm::ir::StructFieldTy::Nested(n.clone()),
                        SectionFieldTy::RefNamed(n) => {
                            return Err(format!(
                                "{}:{}: struct '{}': field '{}': reference-form struct \
                                 types (ref {}) cannot be nested as struct fields",
                                self.file_label, s.line, s.name, fname, n
                            ));
                        }
                    },
                });
            }
            decls.push((s.name.clone(), fields));
        }
        Ok(decls)
    }

    /// G-13 (CHANGES: test-track warning parity with the build path): the
    /// struct-schema advisories for this section's table — the varlen
    /// fixed-head-over-envelope advisory included (`head > 255`, CHANGES
    /// C1/D2-a note). The main compile path surfaces these through
    /// `ParseState::warnings` (`resolve_struct_group_with_warnings` in
    /// parse_top); the test track used to drop them because this side
    /// table resolved through the no-warning wrapper. Advisory-only: a
    /// resolution failure yields no warnings here (the compile error
    /// surfaces unchanged from [`Self::struct_env_for`]).
    pub(crate) fn struct_warnings(&self) -> Vec<String> {
        let Ok(decls) = self.struct_decls() else {
            return Vec::new();
        };
        if decls.is_empty() {
            return Vec::new();
        }
        match crate::vm::ir::struct_schema::resolve_struct_group_with_warnings(
            &decls,
            &HashMap::new(),
        ) {
            Ok((_, warnings)) => warnings,
            Err(_) => Vec::new(),
        }
    }

    pub(crate) fn struct_env_for(
        &self,
        param_structs: &[Option<crate::vm::ir::StructRefShape>],
        ret_struct: &Option<crate::vm::ir::StructRefShape>,
        param_containers: &[Option<crate::vm::ir::ContainerTypeShape>],
        ret_container: &Option<crate::vm::ir::ContainerTypeShape>,
    ) -> Result<StructEnv, String> {
        let decls = self.struct_decls()?;
        // The group resolver carries D-S7/D-S8 (recursion, varlen nesting,
        // container fields, dup names — the parse layer validated shape
        // basics only) and forward references within the section table.
        let schemas = crate::vm::ir::struct_schema::resolve_struct_group(&decls, &HashMap::new())
            .map_err(|e| format!("{}: {}", self.file_label, e))?;
        let mut env = StructEnv::default();
        env.schemas = schemas;
        let nargs = param_structs.len().max(param_containers.len());
        for i in 0..nargs {
            let shape = param_structs.get(i).and_then(|s| s.as_ref());
            let cshape = param_containers.get(i).and_then(|c| c.as_ref());
            let l1 = if let Some(s) = shape {
                match env.schemas.get(s.name()) {
                    Some(schema) => s.to_l1(schema.clone()),
                    None => crate::vm::ir::L1Ty::Unknown,
                }
            } else if let Some(c) = cshape {
                c.resolve_l1(|n| env.schemas.get(n).cloned())
                    .unwrap_or(crate::vm::ir::L1Ty::Unknown)
            } else {
                crate::vm::ir::L1Ty::Unknown
            };
            env.param_l1.push(l1);
        }
        env.ret_l1 = ret_struct
            .as_ref()
            .and_then(|s| {
                env.schemas
                    .get(s.name())
                    .map(|schema| s.to_l1(schema.clone()))
            })
            .or_else(|| {
                ret_container
                    .as_ref()
                    .and_then(|c| c.resolve_l1(|n| env.schemas.get(n).cloned()))
            });
        Ok(env)
    }
}

// ---------------------------------------------------------------------------
// Prepared artifacts (the backend-facing contract)
// ---------------------------------------------------------------------------

/// One compiled main-call template . `codes` is the param prelude
/// (unpacks the one burned argv value) + body with unit splicing already
/// applied. `contracts` is the resolved addrlist order its CALLEXT slots
/// imply (slot 0 = the submitter's `by` account, appended by
/// the submitter; slots 1.. = the referenced callable contracts in
/// first-use order, dedup by address — `main`/`test` never project here).
pub struct MaincallTemplate {
    pub codes: Vec<u8>,
    pub contracts: Vec<Address>,
    /// Signature header: declared (name, type) parameters.
    pub params: Vec<(String, ValueTy)>,
    pub line: u32,
}

/// One compiled test root: bytecode + the unit's lib table + assert lines.
pub struct PreparedRoot {
    pub name: String,
    pub codes: Vec<u8>,
    /// This unit's lib bindings (name, slot) — EXACTLY the
    /// injected pair when the segment declares it (`test` = 254, `main` =
    /// 255, redirect-answered; never an addr-table entry) plus the slot-0
    /// `__main__` dummy that keeps the signer slot taken. Nothing else
    /// projects: link/account rows are address values only.
    pub libs: Vec<(String, u8)>,
    /// Exact source sites for assertion instructions emitted in this root.
    pub assertions: AssertMap,
    pub file: String,
    pub line: u32,
}

/// One prelude deploy, ready for the backend's setup phase : the
/// address is derived deterministically (deploy order × per-deployer nonce),
/// the contract is compiled, the envelope fields resolved.
#[derive(Clone)]
pub struct PreparedDeploy {
    pub name: String,
    pub by: String,
    /// Golden C6: the raw declared ceiling (any integer width); the u8
    /// protocol ceiling rejects it when the deploy tx is built.
    pub gas_max: u64,
    pub construct: Vec<u8>,
    pub addr: Address,
    pub nonce: u32,
    /// The compiled contract (deploy transaction payload).
    pub sto: crate::vm::contract::ContractSto,
    /// Raw `.code` bytes: a silent load instead of a deploy transaction (the
    /// frozen track's `DeployTarget::Code` law — no Construct, no receipt).
    /// `Some` only for `<name>.code` sources; the `sto` is then empty.
    pub code: Option<Vec<u8>>,
    /// Compiled source-file path (`None` when loaded from `.code`); when the failure report builds the sourcemap
    /// it collects function names directly by this path (covering aliased `deploy Alias = Other.fitsh`).
    pub source_path: Option<PathBuf>,
    /// the effective binding table this unit
    /// compiled with (the folded chain with the deploy braces on top —
    /// `merge_bindings`). A later `test.update` of this name reuses the
    /// recorded bindings ("the bindings recorded for contract-upgrade reuse").
    pub bindings: Vec<(String, crate::vm::fitshc::ConstOverride)>,
    pub line: u32,
}

impl PreparedDeploy {
    /// The contract storage of a transaction payload (None for `.code`
    /// loads).
    pub fn sto(&self) -> Option<&crate::vm::contract::ContractSto> {
        self.code.is_none().then_some(&self.sto)
    }
}

impl PreparedSection {
    /// The section's deploy steps in prelude order (`.code` loads included;
    /// the only step kind — T2).
    pub fn deploy_steps(&self) -> impl Iterator<Item = &PreparedDeploy> {
        self.prelude_steps.iter()
    }
}

/// One executable prelude step: the ordered setup input
/// the shared executor runs on the base chain — a deploy transaction or a
/// silent `.code` load (test and call/gas share one law). The world writes
/// (balance / storage / advance) retired from the declaration area; the
/// roots' `test.*` hooks own them.
pub type PreparedStep = PreparedDeploy;

/// Per-deployer deploy-nonce counters (deterministic addresses,
/// `ContractAddress::calculate(by, nonce)`). The prelude planner owns one
/// instance; its final state rides the [`PreparedSection`].  (the one
/// address law): every test root seeds a FRESH stream from this post-prelude
/// state and consumes it in execution order — roots are fork-isolated, so
/// re-seeding per root keeps `test.deploy` addresses identical whether a
/// root runs alone or in a full pass.
#[derive(Default, Clone)]
pub struct DeployCounters {
    nonces: BTreeMap<Address, u32>,
}

impl DeployCounters {
    /// Current nonce counter for a deployer (0 = none yet).
    pub fn nonce_value(&self, by: &Address) -> u32 {
        self.nonces.get(by).copied().unwrap_or(0)
    }

    /// Consume the next nonce for a deployer and derive its address.
    pub fn next_deploy_addr(
        &mut self,
        by: &Address,
        policy: &chain_policy::ChainPolicy,
    ) -> sys::Ret<Address> {
        let n = self.nonces.entry(*by).or_insert(0);
        *n += 1;
        Ok(crate::vm::ContractAddress::calculate(by, &field::Uint4::from(*n), policy)?.to_addr())
    }
}

/// A cross-old-step splice lint. Reports, never gates.
pub struct LintReport {
    pub root: String,
    pub caller: String,
    pub callee: String,
    pub message: String,
}

pub struct PreparedSection {
    pub section: String,
    /// Identity table: accounts + contract names → addresses, carrying the
    /// world-layer base merged under the declaration layer ().
    pub names: Names,
    /// Name → address map for state.json key resolution (balances,
    /// asset_metas issuers, storage contracts — the old backend law), now
    /// over the full merged table (world base + declarations, §4.3).
    pub state_names: HashMap<String, Address>,
    /// The render projection's lookup table (REFACTOR-LIST case B):
    /// `(name, address)` in merge order — `caller` (system base) → world
    /// layer JSON order → declaration-layer new names in source order;
    /// same-name overrides replace in place. The rendered name of an
    /// address = the FIRST hit in this order (testrt-side lookup; the
    /// frozen track keeps its own two-segment dict-order law).
    pub render_names: Vec<(String, Address)>,
    /// The ordered prelude steps: deploys / `.code` loads /
    /// balances / storages / advances in source order — the setup input the
    /// shared executor ([`execute_prelude`]) runs on the base chain.
    pub prelude_steps: Vec<PreparedStep>,
    /// Final deploy-nonce counter state of the prepare phase (the
    /// prelude planning only). The run backend seeds EVERY root's counter
    /// stream from this — consumption happens in execution order, per root
    /// (fork isolation makes re-seeding the determinism guarantee).
    pub deploy_nonces: DeployCounters,
    pub maincalls: BTreeMap<String, MaincallTemplate>,
    pub roots: Vec<PreparedRoot>,
    /// The default-`by` three-level fallback's resolved name (REFACTOR-LIST
    /// §3.5): the section's first identity binding with a private key in
    /// source order (bare imports and RHS declarations share the pool) →
    /// the world layer's first `names` entry with a passphrase (JSON
    /// order) → the system `caller`. This value is terminal — `caller` is
    /// already the third level's answer.
    pub default_by: String,
    pub lints: Vec<LintReport>,
    /// G-13 (CHANGES: test-track warning parity with the build path): this
    /// section's struct-schema advisories ([`SectionRt::struct_warnings`]).
    /// Presented as `Warning:` lines (the build path's line shape) next to
    /// the per-section lints; advisory-only — never fails the run, never
    /// enters the lock format or any bytecode.
    pub warnings: Vec<String>,
    /// the entry file's own contract names. A deploy statement whose
    /// name matches one of these (and carries no explicit source stem)
    /// deploys the ENTRY FILE itself — the retired track's same-file deploy
    /// law. Empty for tests-only entries.
    pub entry_contracts: Vec<String>,
    /// the run's contract assert/abort source-line switch. The
    /// runtime `test.deploy` hook compiles with it, so in-test deploys carry
    /// the same receipt options as the run itself.
    pub assert_lines: bool,
    pub require_as_assert: bool,
    /// C4 / C7: the run's guard level. The runtime `test.deploy` /
    /// `test.update` compiles share it (same law as the flags above — the
    /// deployed bytes must match what the prepare-phase compiles and the
    /// lock header's `guard L<N>` claim).
    pub guard_level: crate::vm::lang::syntax::GuardLevel,
    /// Instantiated lockscripts keyed by scriptmh address.
    pub lockscripts: std::collections::HashMap<Address, crate::vm::fitshc::CompiledLockscript>,
    /// T8 ②: this section's deployed contracts' kernel image ids
    /// (sorted, deduped — the section slice of the lock header's `kernels`).
    pub kernel_ids: Vec<String>,
    /// The EFFECTIVE const override chain (PLAN §value, levels 2–4 folded low →
    /// high by [`merge_const_overrides`]). Rides the section so the runtime
    /// `test.deploy` / `test.update` compiles see the same chain the
    /// prepare-phase compiles saw (and the compile cache keys it).
    pub const_overrides: Vec<(String, crate::vm::fitshc::ConstOverride)>,
    /// Names bound by THIS RUN during prelude planning (explicit/implicit
    /// deploys and lockscript instances) — separates this-run bindings from
    /// `state.json addr` contract anchors inside `names.contracts` so runtime
    /// `test.deploy` / `test.update` backfill applies the exact same priority
    /// chain as `PreludeCtx::resolve_dep`.
    pub runtime_bound: BTreeSet<String>,
    /// CLI `--addr` overrides (PLAN §value level 4) — carried into the runtime
    /// `test.deploy` / `test.update` backfill (below this-run deploys/bindings,
    /// above `state.json addr` and `fitsh.toml [addr]`).
    pub addr_cli: BTreeMap<String, Address>,
    /// World-layer `state.json addr` entries (PLAN §value level 3) — carried into
    /// runtime backfill so contract anchors sit below CLI `--addr` and
    /// non-contract / pass entries produce the same directed error as prepare.
    pub world_forms: HashMap<String, crate::teststate::WorldAddrForm>,
}

/// The whole prepared file — everything the run backend needs.
pub struct PreparedFile {
    pub file: String,
    pub sections: Vec<PreparedSection>,
    pub state: StateJson,
    /// Raw state.json text (the chain builder consumes the text, old law).
    pub state_text: String,
    pub fee: Amount,
    pub base_timestamp: u64,
    /// T8 ②: the lock-header `kernels` — the ENTRY file's kernel
    /// artifacts PLUS every deployed contract's kernel image ids (prelude
    /// deploys included), sorted and deduped. Before this listed the
    /// entry file's own artifacts only, so a kernel contract deployed from
    /// the prelude left the field empty.
    pub kernel_ids: Vec<String>,
}

/// One `main.<name>(args…)` occurrence inside a root body.
struct MainPointRef {
    name: String,
    /// Comma-split top-level argument token slices (may be empty).
    args: Vec<Vec<Token>>,
    line: u32,
}

/// One planned deploy in the planner's cache: its address plus whether a
/// user-written deploy statement produced it. The finished
/// [`PreparedDeploy`] rides the planner's `plan_sink` (source-order
/// placement happens in [`PreludeCtx::run_section`]).
struct PlannedRt {
    addr: Address,
    explicit: bool,
    line: u32,
}

/// The shared prelude planning context: the identity table (world
/// base + declaration layer), the deploy planner state (dependency-first,
/// deterministic per-deployer nonces, pass-2 bare-name backfill) and the
/// ordered [`PreparedStep`] output. `test` builds one per section;
/// `call`/`gas` build ONE and run every section through it in file order
/// (union name table, continuous counters, cross-section duplicate deploys
/// reuse the first plan — the old flattened-planner dedup law).
pub(crate) struct PreludeCtx {
    /// the entry file (same-file deploy source) + its contract names.
    entry: PathBuf,
    entry_contracts: Vec<String>,
    /// The section source directory (deploy source resolution).
    dir: PathBuf,
    /// the run's flavor — deploys carry the debug artifact
    /// under `--debug`, the release artifact otherwise.
    debug_mode: bool,
    /// compile deployed contracts with `--assert-lines`.
    assert_lines: bool,
    require_as_assert: bool,
    /// C4 / C7: the run's guard level — every compile this planner
    /// runs (deploy backfills) carries it.
    guard_level: crate::vm::lang::syntax::GuardLevel,
    src_map: BTreeMap<String, PathBuf>,
    /// fitsh.toml `[addr]` — used only when Names has no deploy for the name.
    addr_fallback: BTreeMap<String, Address>,
    /// CLI `--addr` (PLAN §value level 4): above state.json `addr` contract
    /// entries and `[addr]`, below THIS RUN's deploys / bindings.
    addr_cli: BTreeMap<String, Address>,
    /// Names bound BY THIS RUN after the world base loaded (planned deploys,
    /// lockscript instances) — they outrank the CLI layer in `resolve_dep`.
    runtime_bound: BTreeSet<String>,
    /// The EFFECTIVE const override chain (merged levels 2–4; see
    /// [`merge_const_overrides`]) — every compile this planner runs
    /// (pass-2 deploy backfills) carries it.
    consts: Vec<(String, crate::vm::fitshc::ConstOverride)>,
    /// The toml overlay this preparation reads (Debug for `test`, Release
    /// for `call`/`gas`).
    overlay: Overlay,
    /// Identity table: caller + world base, then each section's declaration
    /// layer in file order (union across sections in call mode).
    pub names: Names,
    /// Deployed/bound contract names in planning order (lib tables, consts).
    pub contract_order: Vec<String>,
    /// Per-deployer deploy-nonce counters (continuous across sections in
    /// call mode).
    pub counters: DeployCounters,
    /// The default `by` of the section being planned (three-level
    /// fallback). In call mode the DRIVER's `by` is the first section's
    /// value that has account bindings (`section_default_bys`).
    default_by: String,
    /// Per-section default-`by` values in file order (call driver's pick).
    pub section_default_bys: Vec<String>,
    /// Whether the section just absorbed declared any account binding.
    section_has_accounts: bool,
    /// Ordered prelude steps (deploys planned inline; balances / storages /
    /// advances resolved at prepare).
    pub steps: Vec<PreparedStep>,
    /// Every planned deploy's compiled contract, by name (`.code` loads
    /// absent) — the call/gas driver's function-table lookup.
    pub stos: BTreeMap<String, crate::vm::contract::ContractSto>,
    /// Planned deploys by name (explicit statements + implicit dependency
    /// plans); implicit re-requests reuse the cached address.
    planned: BTreeMap<String, PlannedRt>,
    /// call mode: a duplicate cross-section deploy reuses the first plan
    /// instead of erroring (the old call prelude's flatten+dedup law).
    dedupe_deploys: bool,
    /// Instantiated lockscripts keyed by scriptmh address.
    pub lockscripts: std::collections::HashMap<Address, crate::vm::fitshc::CompiledLockscript>,
    /// The world layer's name forms (bare `account X` import checks and the
    /// default-`by` fallback read it).
    world_forms: HashMap<String, crate::teststate::WorldAddrForm>,
    /// The same names in state.json JSON order — the level-2 fallback
    /// ("the world layer's first passphrase entry, JSON order") iterates
    /// THIS, not the HashMap (whose order is unspecified). fix: the T6
    /// rewrite iterated the HashMap, which made level 2 nondeterministic
    /// whenever the world layer carries more than one passphrase entry.
    world_order: Vec<String>,
    /// The planner's submission-order output buffer: each `plan_one`
    /// appends its [`PreparedDeploy`] here (implicit dependencies land
    /// before their dependent). `run_section` drains it into the ordered
    /// steps at the deploys' SOURCE positions once the lockscript bindings
    /// exist.
    plan_sink: Vec<PreparedStep>,
    /// T8 ②: kernel image ids seen at every DEPLOYED contract's
    /// compile (the plan-one backfill compiles) — the lock header's
    /// `kernels` collects these alongside the entry file's own artifacts,
    /// sorted + deduped (a kernel contract deployed by the prelude must
    /// turn the lock's kernel fingerprint non-empty).
    pub kernel_ids: BTreeSet<String>,
}

impl PreparedFile {
    /// Selector lookup `section::root` (the run driver's filter helper).
    pub fn find_root(&self, id: &str) -> Option<(&PreparedSection, &PreparedRoot)> {
        self.sections.iter().find_map(|s| {
            s.roots
                .iter()
                .find(|r| format!("{}::{}", s.section, r.name) == id)
                .map(|r| (s, r))
        })
    }
}
