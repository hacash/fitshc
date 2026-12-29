//! Deterministic, per-root test results and transaction observations.
//! A failed submit records a JSON failure key after its gas line. Diagnostic
//! wording, file paths, whitespace and object field order do not affect it.
//! The root result records whether the test itself passed.

/// Strict parsing protects test baselines. Gas reporting only needs the gas lines.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Strict,
    Tolerant,
}

use std::cmp::Ordering;
use std::collections::BTreeSet;

pub const MAGIC: &str = "# fitshc test lock";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockHeader {
    pub params_hash: String,
    pub height: u64,
    pub kernels: Vec<String>,
    /// Guard policy affects the compiled artifact.
    pub guard_level: crate::vm::lang::syntax::GuardLevel,
    /// Burn provenance is informational and excluded from comparisons.
    pub burn: Vec<String>,
}

impl LockHeader {
    pub fn render(&self) -> String {
        format!(
            "# fitshc params mainnet {}  height {}  kernels {}  guard {}",
            self.params_hash,
            self.height,
            self.kernels.join(", "),
            self.guard_level.name()
        )
    }
}

/// One `[id]` block; `lines` are the body lines in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockEntry {
    pub id: String,
    pub lines: Vec<String>,
}

impl LockEntry {
    pub fn new(id: String) -> Self {
        LockEntry {
            id,
            lines: Vec::new(),
        }
    }

    pub fn push(&mut self, line: String) {
        self.lines.push(line);
    }

    pub fn result_ok(&mut self) {
        self.push("result = ok".to_string());
    }

    pub fn result_err(&mut self, err: &str) {
        let flat = err.replace('\n', "\\n");
        self.push(format!("result = {flat}"));
    }

    pub fn gas(&mut self, compute: u64, resource: u64, storage: u64) {
        self.push(Self::gas_line([compute, resource, storage]));
    }

    fn gas_line([compute, resource, storage]: [u64; 3]) -> String {
        format!("gas = compute {compute} resource {resource} storage {storage}")
    }

    pub fn log(&mut self, emitter: &str, parts: &[String]) {
        let mut line = format!("log {emitter}");
        for p in parts {
            line.push(' ');
            line.push_str(p);
        }
        self.push(line);
    }

    pub fn height(&mut self, h: u64) {
        self.push(format!("height {h}"));
    }

    /// `hac alice 100:248 -> 99:248` — change of a HAC balance.
    pub fn change(&mut self, kind: &str, who: &str, from: &str, to: &str) {
        self.push(format!("{kind} {who} {from} -> {to}"));
    }

    pub fn change_asset(&mut self, who: &str, serial: &str, from: &str, to: &str) {
        self.push(format!("asset {who} {serial} {from} -> {to}"));
    }

    pub fn change_storage(&mut self, contract: &str, key: &str, from: &str, to: &str) {
        self.push(format!("storage {contract} {key} = {from} -> {to}"));
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockFile {
    pub header: LockHeader,
    pub entries: Vec<LockEntry>,
}

impl LockFile {
    pub fn new(header: LockHeader) -> Self {
        LockFile {
            header,
            entries: Vec::new(),
        }
    }

    /// Sort entries by `(<section>::<test> base, step index)` — the
    /// order that parallel execution must not disturb.
    pub fn sort(&mut self) {
        self.entries
            .sort_by(|a, b| match (split_id(&a.id), split_id(&b.id)) {
                ((ab, Some(ai)), (bb, Some(bi))) => ab.cmp(&bb).then(ai.cmp(&bi)),
                ((ab, None), (bb, None)) => ab.cmp(&bb),
                ((ab, Some(_)), (bb, None)) => ab.cmp(&bb).then(Ordering::Greater),
                ((ab, None), (bb, Some(_))) => ab.cmp(&bb).then(Ordering::Less),
            });
    }

    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str(MAGIC);
        out.push('\n');
        out.push_str(&self.header.render());
        out.push('\n');
        // the burn records ride under the header
        // line (provenance only; `compare` ignores them).
        for line in &self.header.burn {
            out.push_str(line);
            out.push('\n');
        }
        for e in &self.entries {
            out.push('\n');
            out.push('[');
            out.push_str(&e.id);
            out.push_str("]\n");
            for line in &e.lines {
                out.push_str(line);
                out.push('\n');
            }
        }
        out
    }

    pub fn parse(text: &str) -> Result<LockFile, String> {
        Self::parse_with(text, Mode::Strict)
    }

    /// Both consumers use the same format. Gas reports may skip unknown fields.
    pub fn parse_with(text: &str, mode: Mode) -> Result<LockFile, String> {
        let all: Vec<&str> = text.lines().collect();
        let mut idx = 0usize;
        let first = all.get(idx).copied().unwrap_or("");
        idx += 1;
        if first.trim_end() != MAGIC {
            return Err(format!(
                "not a fitshc lock file: first line must be '{MAGIC}', got '{first}'"
            ));
        }
        let mut header = match mode {
            Mode::Strict => {
                let header_line = all.get(idx).copied().unwrap_or("");
                idx += 1;
                parse_header(header_line)?
            }
            Mode::Tolerant => {
                // Header is optional; a bare `# fitshc …` line is parsed
                // tolerantly (unknown chunks skipped). Anything else before
                // the first `[entry]` is ignored except orphan `gas` lines.
                if let Some(line) = all.get(idx).copied() {
                    if line.starts_with("# fitshc ") {
                        idx += 1;
                        parse_header_tolerant(line)
                    } else {
                        default_tolerant_header()
                    }
                } else {
                    default_tolerant_header()
                }
            }
        };
        // `# burn ...` lines ride under the header
        // (provenance only). Older locks have none.
        while let Some(line) = all.get(idx) {
            if line.starts_with("# burn ") {
                header.burn.push((*line).to_string());
                idx += 1;
            } else {
                break;
            }
        }
        let mut entries = Vec::new();
        let mut seen = BTreeSet::new();
        let mut current: Option<LockEntry> = None;
        for line in &all[idx..] {
            if line.is_empty() {
                continue;
            }
            if let Some(id) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
                if let Some(entry) = current.take() {
                    entries.push(entry);
                }
                if id.is_empty() {
                    return Err(format!("lock file: duplicate or empty entry id '{id}'"));
                }
                if mode == Mode::Strict && !seen.insert(id) {
                    return Err(format!("lock file: duplicate or empty entry id '{id}'"));
                }
                current = Some(LockEntry::new(id.to_string()));
            } else if current.is_none() {
                match mode {
                    Mode::Strict => {
                        return Err(format!("lock file: content before first [entry]: '{line}'"));
                    }
                    Mode::Tolerant => {
                        // gas_report: orphan gas before an entry is an error;
                        // every other preamble line (comments, junk) is skipped.
                        if line.starts_with("gas ") {
                            return Err(format!(
                                "lock file: gas line before first [entry]: '{line}'"
                            ));
                        }
                    }
                }
            } else if let Some(entry) = current.as_mut() {
                if mode == Mode::Strict {
                    if line.starts_with("revert = ") {
                        return Err(format!("{}: expected a structured failure", entry.id));
                    }
                    if let Some(raw) = line.strip_prefix("failure = ") {
                        let key = parse_failure(raw).map_err(|e| format!("{}: {e}", entry.id))?;
                        entry.lines.push(format!("failure = {key}"));
                        continue;
                    }
                }
                entry.lines.push((*line).to_string());
            }
        }
        if let Some(entry) = current.take() {
            entries.push(entry);
        }
        Ok(LockFile { header, entries })
    }
}

/// Validate both the surface error and the nested VM and host codes.
/// Sort keys recursively so whitespace and object order have no significance.
fn parse_failure(raw: &str) -> Result<serde_json::Value, String> {
    use serde_json::Value;
    let mut key: Value =
        serde_json::from_str(raw).map_err(|e| format!("invalid failure record: {e}"))?;
    if !key["stage"].is_string()
        || !matches!(key["exit"].as_str(), Some("revert" | "fault" | "abort"))
    {
        return Err("invalid failure stage or exit".into());
    }
    let code = |v: &Value| v.as_u64().is_some_and(|n| u16::try_from(n).is_ok());
    let valid_origin = |record: &Value| {
        record["origin"]
            .as_u64()
            .is_some_and(|n| u8::try_from(n).is_ok())
    };
    if !code(&key["code"])
        || !valid_origin(&key)
        || ["vm", "cause"]
            .iter()
            .any(|k| key.get(*k).is_some_and(|n| !code(n)))
        || key.get("host").is_some_and(|h| {
            !code(&h["code"])
                || !valid_origin(h)
                || !code(&h["action"])
                || !h["revert"].is_boolean()
        })
    {
        return Err("invalid failure code or origin".into());
    }
    if key
        .get("value")
        .is_some_and(|v| !v["type"].is_string() || v.get("data").is_none())
    {
        return Err("invalid typed failure value".into());
    }
    key.sort_all_objects();
    Ok(key)
}

fn parse_header(line: &str) -> Result<LockHeader, String> {
    parse_header_ex(line, Mode::Strict)
}

fn default_tolerant_header() -> LockHeader {
    LockHeader {
        params_hash: String::new(),
        height: 0,
        kernels: Vec::new(),
        guard_level: crate::vm::lang::syntax::GuardLevel::L2,
        burn: Vec::new(),
    }
}

fn parse_header_tolerant(line: &str) -> LockHeader {
    parse_header_ex(line, Mode::Tolerant).unwrap_or_else(|_| default_tolerant_header())
}

fn parse_header_ex(line: &str, mode: Mode) -> Result<LockHeader, String> {
    let rest = line
        .strip_prefix("# fitshc ")
        .ok_or_else(|| format!("lock file: header must start with '# fitshc ', got '{line}'"))?;
    let mut params_hash = None;
    let mut height = None;
    let mut kernels = None;
    let mut guard_level = None;
    let mut seen = BTreeSet::new();
    // Split runs of two spaces, then key-value by single space.
    for chunk in rest.split("  ") {
        let chunk = chunk.trim();
        if chunk.is_empty() {
            continue;
        }
        if mode == Mode::Strict && !seen.insert(chunk.split_whitespace().next().unwrap()) {
            return Err(format!("lock file: duplicate header field '{chunk}'"));
        }
        if let Some(v) = chunk.strip_prefix("params mainnet ") {
            params_hash = Some(v.trim().to_string());
        } else if let Some(v) = chunk.strip_prefix("height ") {
            match v.trim().parse::<u64>() {
                Ok(n) => height = Some(n),
                Err(_) if mode == Mode::Tolerant => {}
                Err(_) => {
                    return Err(format!("lock file: header height '{v}' is not an integer"));
                }
            }
        } else if let Some(v) = chunk
            .strip_prefix("kernels ")
            .or_else(|| (chunk == "kernels").then_some(""))
        {
            kernels = Some(
                v.split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect(),
            );
        } else if let Some(v) = chunk.strip_prefix("guard ") {
            match crate::vm::lang::syntax::GuardLevel::parse(v) {
                Some(l) => guard_level = Some(l),
                None if mode == Mode::Tolerant => {}
                None => {
                    return Err(format!(
                        "lock file: header guard level '{v}' is not 0-3/L0-L3"
                    ));
                }
            }
        } else if mode == Mode::Strict {
            return Err(format!("lock file: unknown header chunk '{chunk}'"));
        }
        // Tolerant: unknown chunks are skipped (gas_report law).
    }
    if mode == Mode::Strict {
        for (name, present) in [
            ("params mainnet <hash>", params_hash.is_some()),
            ("height <N>", height.is_some()),
            ("kernels", kernels.is_some()),
            ("guard", guard_level.is_some()),
        ] {
            if !present {
                return Err(format!("lock file: header missing '{name}'"));
            }
        }
    }
    Ok(LockHeader {
        params_hash: params_hash.unwrap_or_default(),
        height: height.unwrap_or_default(),
        kernels: kernels.unwrap_or_default(),
        guard_level: guard_level.unwrap_or(crate::vm::lang::syntax::GuardLevel::L2),
        burn: Vec::new(),
    })
}

/// Split `<section>::<test>` / `<section>::<test>#3` into base and step index.
fn split_id(id: &str) -> (String, Option<u32>) {
    match id.rsplit_once('#') {
        Some((base, idx)) => match idx.parse::<u32>() {
            Ok(n) => (base.to_string(), Some(n)),
            Err(_) => (id.to_string(), None),
        },
        None => (id.to_string(), None),
    }
}

/// Compare a fresh run against the locked file. Returns the list of
/// problems (empty = pass). `reject_new`: entries missing from the locked
/// file are failures (`--locked`); otherwise they are new tests.
pub fn compare(current: &LockFile, locked: &LockFile, reject_new: bool) -> Vec<String> {
    compare_ex(current, locked, reject_new, false)
}

/// Like [`compare`], with optional height skip (T15 `--ignore-lock-height`).
pub fn compare_ex(
    current: &LockFile,
    locked: &LockFile,
    reject_new: bool,
    ignore_height: bool,
) -> Vec<String> {
    let mut problems = Vec::new();
    // (wire-B: `header.burn` deliberately does not compare — the burn
    // records are provenance; the entries pin the behavior.)
    let height_same = ignore_height || current.header.height == locked.header.height;
    let header_same = current.header.params_hash == locked.header.params_hash
        && current.header.guard_level == locked.header.guard_level
        && height_same
        && current.header.kernels == locked.header.kernels;
    if ignore_height && current.header.height != locked.header.height {
        eprintln!(
            "note: lock header height differs (was {}, now {}) — ignored by --ignore-lock-height",
            locked.header.height, current.header.height
        );
    }
    if !header_same {
        problems.push(format!(
            "lock header changed:\n  was: {}\n  now: {}",
            locked.header.render(),
            current.header.render()
        ));
    }
    let entries: std::collections::BTreeMap<_, _> =
        locked.entries.iter().map(|e| (e.id.as_str(), e)).collect();
    let mut seen = BTreeSet::new();
    for entry in &current.entries {
        seen.insert(entry.id.as_str());
        match entries.get(entry.id.as_str()) {
            None => {
                if reject_new {
                    problems.push(format!(
                        "[{}] not in the lock file (--locked rejects new tests)",
                        entry.id
                    ));
                }
            }
            Some(old) => {
                if old.lines != entry.lines {
                    problems.push(format!(
                        "[{}] changed:\n{}",
                        entry.id,
                        diff_lines(&old.lines, &entry.lines)
                    ));
                }
            }
        }
    }
    for entry in &locked.entries {
        if !seen.contains(entry.id.as_str()) {
            problems.push(format!(
                "[{}] is locked but this run produced no result (stale entry?)",
                entry.id
            ));
        }
    }
    problems
}

/// Replace every selected, successful root and all its steps. Unless pruning,
/// retain the previous records for failed roots and roots outside a selection.
/// A full run drops entries for tests that no longer exist.
pub fn merge_selected(
    current: &LockFile,
    old: &LockFile,
    selected_bases: Option<&BTreeSet<String>>,
    failed_bases: &BTreeSet<String>,
    prune: bool,
) -> LockFile {
    let base = |id: &str| -> String {
        match id.rsplit_once('#') {
            Some((b, _)) => b.to_string(),
            None => id.to_string(),
        }
    };
    let current_bases: BTreeSet<String> = current.entries.iter().map(|e| base(&e.id)).collect();
    let mut merged = LockFile::new(current.header.clone());
    for entry in &old.entries {
        let b = base(&entry.id);
        if failed_bases.contains(&b) {
            if !prune {
                // rule 2: the root failed, its old locked result survives
                // (unless --prune drops it with the rest).
                merged.entries.push(entry.clone());
            }
        } else if !prune
            && let Some(sel) = selected_bases
            && !sel.contains(&b)
            && !current_bases.contains(&b)
        {
            // F3.3 rule 3: unselected and not re-run — untouched.
            merged.entries.push(entry.clone());
        }
    }
    for entry in &current.entries {
        if failed_bases.contains(&base(&entry.id)) {
            continue; // rule 2: a failed root's fresh entries never bless
        }
        merged.entries.push(entry.clone());
    }
    merged.sort();
    merged
}

fn diff_lines(old: &[String], new: &[String]) -> String {
    let mut out = String::new();
    for (i, o) in old.iter().enumerate() {
        match new.get(i) {
            Some(n) if n == o => {}
            Some(n) => {
                out.push_str(&format!("  - {o}\n"));
                out.push_str(&format!("  + {n}\n"));
            }
            None => out.push_str(&format!("  - {o}\n")),
        }
    }
    for n in new.iter().skip(old.len()) {
        out.push_str(&format!("  + {n}\n"));
    }
    out
}
