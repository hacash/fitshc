use super::FnSign;
/// Canonical parameter/return type carried in `FnShapeEntry` for compile-time
/// framed-call checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeaderParamTy {
    Scalar(crate::value::ValueTy),
    Struct {
        name: String,
        /// Canonical layout fingerprint of the struct definition in the
        /// declaring contract (`None` for legacy headers without struct table).
        fingerprint: Option<[u8; 32]>,
    },
    RefStruct {
        name: String,
        fingerprint: Option<[u8; 32]>,
    },
    /// Flat container parameter/return (`list<T>` / `map<K, V>`, D9).
    /// Wire stays `Compo`; compile-time call-site checks enforce exact match.
    Container(crate::ir::ContainerTypeShape),
    Dynamic,
}

/// Canonical layout fingerprint of a `StructSchema`: SHA-256 (`sys::calculate_hash`)
/// of the domain-separated field sequence `(name, ty, width)`.
/// Intentionally excludes the top-level struct name so nominal equality is
/// checked separately from structural layout equality.
pub fn struct_layout_fingerprint(schema: &crate::ir::StructSchema) -> [u8; 32] {
    let mut buf = Vec::with_capacity(64);
    buf.extend_from_slice(b"fitsh.struct.layout.v1\0");
    buf.push(u8::from(schema.is_fixed()));
    buf.extend_from_slice(&(schema.fields.len() as u32).to_be_bytes());
    for f in &schema.fields {
        buf.extend_from_slice(&(f.name.len() as u32).to_be_bytes());
        buf.extend_from_slice(f.name.as_bytes());
        match &f.ty {
            crate::ir::StructFieldTy::Scalar(vt) => {
                buf.push(0u8);
                buf.push(*vt as u8);
                let width: u32 = match vt {
                    crate::value::ValueTy::Bool | crate::value::ValueTy::U8 => 1,
                    crate::value::ValueTy::U16 => 2,
                    crate::value::ValueTy::U32 => 4,
                    crate::value::ValueTy::U64 => 8,
                    crate::value::ValueTy::U128 => 16,
                    crate::value::ValueTy::Address => 21,
                    _ => 0,
                };
                buf.extend_from_slice(&width.to_be_bytes());
            }
            crate::ir::StructFieldTy::Nested(nested_name) => {
                buf.push(1u8);
                buf.extend_from_slice(&(nested_name.len() as u32).to_be_bytes());
                buf.extend_from_slice(nested_name.as_bytes());
                if let Some(nf) = schema.nested.iter().find(|n| n.name == f.name) {
                    let sub_fp = struct_layout_fingerprint(&nf.schema);
                    buf.extend_from_slice(&sub_fp);
                }
            }
        }
    }
    sys::calculate_hash(&buf)
}

/// How a contract function declared its parameters. FitSH compilation
/// pre-scans every plain function of the contract so call sites can compare
/// their argument count against the declaration, regardless of definition
/// order. `Untyped` parameters compile to the `()` signature plus a
/// `param { .. }` prelude, so their declared count is not enforced at the
/// signature level.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnShapeEntry {
    pub name: String,
    pub shape: FnParamShape,
    /// Declared parameter types in declaration order (empty for untyped /
    /// zero-arg / legacy headers).
    pub param_tys: Vec<HeaderParamTy>,
    /// Declared return type (`None` if omitted / legacy header).
    pub ret_ty: Option<HeaderParamTy>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnParamShape {
    /// `()` — no parameters; the call data is popped. Calling it with
    /// arguments compiles (the data is discarded) but warns.
    Zero,
    /// Every parameter declared `name: type`; `n` is the parameter count.
    Typed(usize),
    /// Every parameter omitted its type; `n` is the parameter count. One
    /// untyped parameter accepts any call data; several constrain the count
    /// through the UNPACK prelude only.
    Untyped(usize),
}

/// Signatures of one externally supplied header file (`<Name>.fitsh`, T3):
/// only the contract name, the plain/rv64im function declarations and the
/// referenced library names are read — bodies are never compiled. Built by
/// `vm::fitshc::collect::scan_header_signatures` from text the CLI read;
/// the vm itself touches no file system.
#[derive(Debug, Clone, Default)]
pub struct HeaderSigTable {
    /// The `contract <Name>` the header declares (must equal the name the
    /// entry references it by).
    pub contract_name: String,
    /// Declared functions by selector (same key as `HeaderCallTable::
    /// own_funcs`, so call sites check name and arity from the selector
    /// alone). Abstract hooks are not callable from source and are skipped.
    pub funcs: std::collections::HashMap<FnSign, FnShapeEntry>,
    /// Library names the header itself references (`library [A, B]`),
    /// for cycle detection between headers.
    pub lib_refs: Vec<String>,
    /// Struct definitions declared in this header: `name -> layout fingerprint`
    ///. Empty for legacy headers without struct declarations.
    pub struct_fingerprints: std::collections::HashMap<String, [u8; 32]>,
}

/// Everything a call site needs to check a named selector against:
/// this contract's own functions (rv64im included), the directly inherited
/// contracts and directly declared libraries whose headers were loaded.
/// `enabled` is false on every non-contract path (library payloads,
/// decompile-recompile, rv64im kernel bodies), so those callers see no
/// behavior change. C2/G3 narrows what `enabled` gates: only the
/// header-derived NAME checks read it — the ARGUMENT checks (framed call
/// types, arity) follow the signature tables themselves, so an
/// own-functions-only contract checks its call sites with the switch off
/// too.
#[derive(Debug, Clone, Default)]
pub struct HeaderCallTable {
    /// Whether the header-derived name checks run (fitshc contract
    /// compilation through `parse_top_level` only). C2/G3: argument checks
    /// no longer read this flag — they arm on table data.
    pub enabled: bool,
    /// This contract's own functions by selector, rv64im declarations
    /// included (so `self::<kernel>` calls are not misreported).
    pub own_funcs: std::collections::HashMap<FnSign, FnShapeEntry>,
    /// Struct return shapes of this contract's own functions (L1
    /// sideband: `var m = self.midpoint(p, q)` carries `Struct`/`RefStruct`).
    pub own_ret_structs: std::collections::HashMap<FnSign, crate::ir::StructRefShape>,
    /// Struct parameter shapes of this contract's own functions (L1
    /// sideband: framed self-calls reject cross-form / cross-nominal args).
    pub own_param_structs:
        std::collections::HashMap<FnSign, Vec<Option<crate::ir::StructRefShape>>>,
    /// Flat container return shapes of this contract's own functions
    /// (L1 sideband: `var l = self.make()` carries `List`/`Map`).
    pub own_ret_containers: std::collections::HashMap<FnSign, crate::ir::ContainerTypeShape>,
    /// Flat container parameter shapes of this contract's own functions
    /// (L1 sideband: framed calls check exact container match).
    pub own_param_containers:
        std::collections::HashMap<FnSign, Vec<Option<crate::ir::ContainerTypeShape>>>,
    /// Directly inherited contract names in declaration order, headers or
    /// not (an `inherit` without a header just contributes no signatures).
    pub parents: Vec<String>,
    /// Header signature tables of those parents that have one.
    pub parent_tables: std::collections::HashMap<String, HeaderSigTable>,
    /// Whether every entry in `parents` had a loadable header. Name checks
    /// against the parent set are skipped while this is false (a missing
    /// header must not fabricate "not found" errors).
    pub parents_complete: bool,
    /// Header signature tables of the directly declared libraries that have
    /// one, keyed by library name.
    pub lib_tables: std::collections::HashMap<String, HeaderSigTable>,
}

impl HeaderCallTable {
    /// Resolve a call against this unit. The caller supplies its actual
    /// library slot bindings, which need not follow declaration order.
    #[cfg(feature = "syntax")]
    pub(crate) fn resolve_call<'a>(
        &self,
        call: super::CallSpec,
        lib_name: impl FnOnce(u8) -> Option<&'a str>,
    ) -> Option<&FnShapeEntry> {
        use super::{CallSpec, CallTarget};
        match call {
            CallSpec::Invoke {
                target: CallTarget::Self_,
                selector,
                ..
            } => self.own_funcs.get(&selector),
            CallSpec::Invoke {
                target: CallTarget::This | CallTarget::Upper,
                selector,
                ..
            } => self
                .own_funcs
                .get(&selector)
                .or_else(|| self.parent_declaring(selector).map(|(_, entry)| entry)),
            CallSpec::Invoke {
                target: CallTarget::Super,
                selector,
                ..
            } => self.parent_declaring(selector).map(|(_, entry)| entry),
            CallSpec::Invoke {
                target: CallTarget::Ext(lib) | CallTarget::Use(lib),
                selector,
                ..
            }
            | CallSpec::Splice { lib, selector } => {
                self.lib_tables.get(lib_name(lib)?)?.funcs.get(&selector)
            }
        }
    }

    /// whether the check engine has ANY table it could
    /// consult — the injection gate in `compile_body` arms when the feature
    /// master switch is on (`enabled`), when this predicate holds, or (C2/
    /// G3) when `own_funcs` is non-empty, so a caller without its own
    /// struct/container signatures still gets framed checks (same-cluster /
    /// nominal / fingerprint / container-exact) against the parent /
    /// library tables it does carry (plan A5/A9: check coverage must not
    /// depend on the caller itself using type syntax), and every typed
    /// own-function call site is checked with the master switch off
    /// (C2/G3: argument checks follow the signature table). `own_funcs` is
    /// deliberately NOT part of THIS predicate (it would pin it open for
    /// every contract); the G3 arm reads it separately at the gate.
    pub fn has_lookup_tables(&self) -> bool {
        !self.own_ret_structs.is_empty()
            || !self.own_param_structs.is_empty()
            || !self.own_ret_containers.is_empty()
            || !self.own_param_containers.is_empty()
            || !self.parent_tables.is_empty()
            || !self.lib_tables.is_empty()
    }

    /// The first parent (in `inherit` order) whose header declares `sign`.
    pub fn parent_declaring(&self, sign: FnSign) -> Option<(&str, &FnShapeEntry)> {
        self.parents.iter().find_map(|p| {
            self.parent_tables
                .get(p)
                .and_then(|t| t.funcs.get(&sign).map(|e| (p.as_str(), e)))
        })
    }

    /// Whether any parent's header declares `sign`.
    pub fn any_parent_declares(&self, sign: FnSign) -> bool {
        self.parent_tables
            .values()
            .any(|t| t.funcs.contains_key(&sign))
    }
}
