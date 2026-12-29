//! Request resolution: turn collected `function rv64im` declarations into
//! concrete kernel sources, mirroring the priority order of the design doc.
//!
//! For a declaration `function rv64im <name>(...)` without `= 0x...`, in the
//! directory of the `.fitsh` file:
//!
//! 1. `--calc <name>=<path>` — explicit override; the path may be a packed
//!    `.hcf1` container or a raw `.elf` (packed with the CLI IO flags or the
//!    defaults).
//!
//! Then sources and prebuilt artifacts in one of two orders:
//!
//! * default — `<name>.rs` → `calc/<name>.rs` → `<name>.hcf1` → `<name>.elf`
//!   (a native fitsh kernel body sits between the override and the files);
//! * `--use-cache` — `<name>.hcf1` → `<name>.elf` → fitsh body →
//!   `<name>.rs` → `calc/<name>.rs`.
//!
//! Source files win over prebuilt artifacts by default so a stale `.hcf1`
//! can never be deployed by accident; `--use-cache` is the explicit
//! "the prebuilt artifacts are the deliverable" choice (sources remain the
//! fallback when no artifact exists).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::vm::calc::container::CalcContainer;
use crate::vm::calc::verify::verify_container_with_cap;
use crate::vm::calc::{PackReason, SpaceCap, pack_elf_detailed};
use crate::vm::fitshc::CalcRequest;

use crate::meta::{KernelMeta, MemSpec, ProfileName, parse_kernel_meta};

/// Packing parameters used for bare `.elf` inputs (`--calc name=x.elf`,
/// `<name>.elf` fallback, and `fitshc pack`). An ELF carries no `// fitshc:`
/// header, so the CLI flags land here; they mirror the metadata defaults.
#[derive(Debug, Clone)]
pub struct ElfDefaults {
    pub profile: ProfileName,
    pub input_max: u16,
    pub output_max: u16,
    pub hash: bool,
    /// Explicit memory admission or minimum-fit `auto`.
    pub mem: MemSpec,
}

impl Default for ElfDefaults {
    fn default() -> Self {
        // Mirrors the `// fitshc:` metadata defaults.
        ElfDefaults {
            profile: ProfileName::Rv64im,
            input_max: 1024,
            output_max: 1024,
            hash: false,
            mem: MemSpec::Auto,
        }
    }
}

/// How a request was satisfied.
#[derive(Debug, Clone)]
pub enum Resolution {
    /// Rust kernel source, auto-compiled by the build engine.
    Rs {
        path: PathBuf,
        meta: KernelMeta,
        has_input: bool,
    },
    /// Packed container file (`.hcf1` or an explicit override of one).
    Container(PathBuf),
    /// Raw ELF, packed later with the CLI's `ElfDefaults`.
    Elf(PathBuf),
    /// A native fitsh kernel body (`function rv64im f(...) { ... }`):
    /// lowered by the fitsh→RV64IM backend, no rust toolchain involved.
    /// An explicit `--calc` override redirects to a file kernel instead.
    FitshBody { req: CalcRequest },
}

impl Resolution {
    pub fn origin(&self) -> &'static str {
        match self {
            Resolution::Rs { .. } => "rust-source",
            Resolution::Container(_) => "prebuilt-container",
            Resolution::Elf { .. } => "prebuilt-elf",
            Resolution::FitshBody { .. } => "fitsh-source",
        }
    }
}

/// Resolve every request. Duplicated names (a compile error later in
/// `compile_with_rv64im`) are collapsed here.
pub fn resolve_requests(
    fitsh_path: &Path,
    requests: &[CalcRequest],
    overrides: &BTreeMap<String, PathBuf>,
    prefer_artifacts: bool,
) -> Result<Vec<(String, Resolution)>, String> {
    let dir = fitsh_path.parent().unwrap_or(Path::new("."));
    let mut out = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for req in requests {
        if !seen.insert(req.name.clone()) {
            continue;
        }
        let res = resolve_one(dir, req, overrides, prefer_artifacts)?;
        out.push((req.name.clone(), res));
    }
    Ok(out)
}

fn resolve_one(
    dir: &Path,
    req: &CalcRequest,
    overrides: &BTreeMap<String, PathBuf>,
    prefer_artifacts: bool,
) -> Result<Resolution, String> {
    let name = &req.name;
    let mut searched: Vec<String> = Vec::new();

    // 1. explicit override
    if let Some(path) = overrides.get(name) {
        return classify_override(path, req);
    }

    // 2. native fitsh kernel body (no file needed). Default order: first
    //    source form; under `--use-cache` the prebuilt artifacts jump ahead
    //    of every source form.
    if req.body.is_some() && !prefer_artifacts {
        return Ok(Resolution::FitshBody { req: req.clone() });
    }

    // 3. `--use-cache`: pre-packed container and pre-compiled ELF before any
    //    source (the explicit "the build outputs are the deliverable" choice).
    if prefer_artifacts {
        let hcf1 = dir.join(format!("{name}.hcf1"));
        searched.push(hcf1.display().to_string());
        if hcf1.is_file() {
            return Ok(Resolution::Container(hcf1));
        }
        let elf = dir.join(format!("{name}.elf"));
        searched.push(elf.display().to_string());
        if elf.is_file() {
            return Ok(Resolution::Elf(elf));
        }
        if req.body.is_some() {
            return Ok(Resolution::FitshBody { req: req.clone() });
        }
    }

    // 4./5. rust sources. Default order: sources win over prebuilt artifacts
    // so a stale `.hcf1` can never be deployed by accident.
    for cand in [
        dir.join(format!("{name}.rs")),
        dir.join(format!("calc/{name}.rs")),
    ] {
        searched.push(cand.display().to_string());
        if cand.is_file() {
            let source = std::fs::read_to_string(&cand)
                .map_err(|e| format!("read {}: {e}", cand.display()))?;
            let meta = parse_kernel_meta(&cand, &source)?;
            return Ok(Resolution::Rs {
                path: cand,
                meta,
                has_input: req.has_input,
            });
        }
    }

    // 6./7. prebuilt artifacts (default order: after the sources).
    if !prefer_artifacts {
        let hcf1 = dir.join(format!("{name}.hcf1"));
        searched.push(hcf1.display().to_string());
        if hcf1.is_file() {
            return Ok(Resolution::Container(hcf1));
        }
        let elf = dir.join(format!("{name}.elf"));
        searched.push(elf.display().to_string());
        if elf.is_file() {
            return Ok(Resolution::Elf(elf));
        }
    }

    let sig = if req.has_input {
        format!("pub fn {name}(input: &[u8], out: &mut [u8]) -> usize")
    } else {
        format!("pub fn {name}(out: &mut [u8]) -> usize")
    };
    Err(format!(
        "no kernel found for 'function rv64im {name}'\n  searched:\n    {}\n  \
         provide {name}.rs defining `{sig}`, \
         or a {name}.hcf1 / {name}.elf artifact, or pass --calc {name}=<path>",
        searched.join("\n    ")
    ))
}

fn classify_override(path: &Path, req: &CalcRequest) -> Result<Resolution, String> {
    if !path.is_file() {
        return Err(format!("--calc override {} does not exist", path.display()));
    }
    match path.extension().and_then(|e| e.to_str()) {
        Some("rs") => {
            let source = std::fs::read_to_string(path)
                .map_err(|e| format!("read {}: {e}", path.display()))?;
            let meta = parse_kernel_meta(path, &source)?;
            Ok(Resolution::Rs {
                path: path.to_path_buf(),
                meta,
                has_input: req.has_input,
            })
        }
        Some("hcf1") | Some("hcf") => Ok(Resolution::Container(path.to_path_buf())),
        Some("elf") => Ok(Resolution::Elf(path.to_path_buf())),
        other => Err(format!(
            "--calc override {} has unsupported type {:?} (expected .rs, .hcf1 or .elf)",
            path.display(),
            other
        )),
    }
}

/// Load and verify a `.hcf1` container file for injection.
pub fn load_container_file(
    path: &Path,
    cap: &SpaceCap,
) -> Result<(CalcContainer, Vec<u8>), String> {
    let bytes = std::fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let (c, used) =
        CalcContainer::decode(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    if used != bytes.len() {
        return Err(format!(
            "{}: trailing bytes after container",
            path.display()
        ));
    }
    verify_container_with_cap(&c, cap).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((c, bytes))
}

/// The same verified image and typed rejection reach all ELF consumers.
#[derive(Clone, Copy)]
pub(crate) enum ElfSource<'a> {
    File(&'a Path),
    RustKernel(&'a str),
}

impl ElfSource<'_> {
    fn hint(self, reason: PackReason, meta: &KernelMeta, cap: &SpaceCap) -> Option<String> {
        use PackReason::*;
        let profile = meta.profile.as_str();
        let rust = matches!(self, Self::RustKernel(_));
        Some(match reason {
            MalformedElf | Container => return None,
            Relocation | Linkage | SegmentLayout if rust =>
                "check the generated `-T container.ld` linker script and ensure the kernel is statically linked without relocations, TLS or dynamic dependencies".into(),
            Relocation | Linkage | SegmentLayout =>
                "link a static RISC-V executable with `-T container.ld`, separate executable and writable PT_LOAD segments and no relocations or TLS".into(),
            IsaProfile | Instruction if rust => format!(
                "check that the kernel and its dependencies target profile {profile}. Try --strict and avoid instructions outside the selected profile"
            ),
            IsaProfile | Instruction => format!(
                "check the executable segments and select the ISA profile used by the ELF (current profile {profile})"
            ),
            Memory => format!(
                "the image and IO buffers must fit within {} KiB. Reduce static data or adjust {}",
                cap.calc_mem_kib_max, if rust { "`// fitshc: mem_kib`" } else { "the memory setting" }
            ),
            ImageSize =>
                "shrink the kernel or split it across separate calc functions".into(),
        })
    }

    pub(crate) fn pack(
        self,
        elf: &[u8],
        meta: &KernelMeta,
        cap: &SpaceCap,
    ) -> Result<(CalcContainer, Vec<u8>), String> {
        let mem = match meta.mem_kib {
            MemSpec::Auto => None,
            MemSpec::KiB(kib) => Some(kib),
        };
        pack_elf_detailed(
            cap,
            elf,
            meta.profile_byte(),
            mem,
            meta.input_max,
            meta.output_max,
        )
        .map_err(|e| {
            let mut message = match self {
                Self::File(path) => format!("{}: {e}", path.display()),
                Self::RustKernel(name) => format!("kernel '{name}': {e}"),
            };
            if let Some(hint) = self.hint(e.reason, meta, cap) {
                message.push_str("\nhint: ");
                message.push_str(&hint);
            }
            message
        })
    }
}

/// Pack a `.elf` file with the effective `ElfDefaults` (profile, IO sizes,
/// `mem`), verified under `cap`.
pub fn pack_elf_file(
    path: &Path,
    elf_defaults: &ElfDefaults,
    cap: &SpaceCap,
) -> Result<(CalcContainer, Vec<u8>), String> {
    let elf = std::fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let meta = KernelMeta {
        profile: elf_defaults.profile,
        input_max: elf_defaults.input_max,
        output_max: elf_defaults.output_max,
        mem_kib: elf_defaults.mem,
        hash: elf_defaults.hash,
    };
    ElfSource::File(path).pack(&elf, &meta, cap)
}
