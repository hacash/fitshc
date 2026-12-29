//! `// fitshc:` header metadata for auto-built rv64im kernels.
//!
//! The user's `<name>.rs` is a plain Rust *module* (the build tool wraps it
//! in a generated crate), so crate-level attributes and proc-macros are not
//! available for metadata; a sidecar TOML file would drift from the source.
//! The header comment block is inert to rustc, sits next to the code it
//! describes, and has a strict five-key schema: unknown keys, duplicate keys
//! and malformed values are errors carrying the file name and line number.
//!
//! Metadata only steers the **build** (target recipe, IO regions, memory
//! admission). The runtime source of truth is always the container header.

use std::path::Path;

use crate::vm::calc::container::{
    CALC_PROFILE_BITMANIP, CALC_PROFILE_COMPRESSED, CALC_PROFILE_HASH,
};

/// Kernel ISA profile names accepted by `// fitshc: profile = ...`. The fitsh
/// keyword stays `rv64im` (the engine family); the profile only decides how
/// the kernel is compiled and which container-profile bit is set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProfileName {
    Rv64im,
    Rv64imb,
    Rv64imc,
    Rv64imcb,
}

impl ProfileName {
    pub const ALL: [ProfileName; 4] = [
        ProfileName::Rv64im,
        ProfileName::Rv64imb,
        ProfileName::Rv64imc,
        ProfileName::Rv64imcb,
    ];

    pub fn as_str(&self) -> &'static str {
        match self {
            ProfileName::Rv64im => "rv64im",
            ProfileName::Rv64imb => "rv64imb",
            ProfileName::Rv64imc => "rv64imc",
            ProfileName::Rv64imcb => "rv64imcb",
        }
    }

    pub fn parse(word: &str) -> Option<ProfileName> {
        ProfileName::ALL.into_iter().find(|p| p.as_str() == word)
    }

    /// Container profile bits without the HASH opt-in.
    pub fn profile_bits(&self) -> u8 {
        match self {
            ProfileName::Rv64im => 0,
            ProfileName::Rv64imb => CALC_PROFILE_BITMANIP,
            ProfileName::Rv64imc => CALC_PROFILE_COMPRESSED,
            ProfileName::Rv64imcb => CALC_PROFILE_BITMANIP | CALC_PROFILE_COMPRESSED,
        }
    }
}

/// `mem_kib` admission: the smallest memory that fits the image plus the
/// 2 KiB minimum stack (`pack_elf_min_mem`), or an explicit value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemSpec {
    Auto,
    KiB(u32),
}

/// Parsed `// fitshc:` header of a kernel source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelMeta {
    pub profile: ProfileName,
    pub input_max: u16,
    pub output_max: u16,
    pub mem_kib: MemSpec,
    pub hash: bool,
}

impl Default for KernelMeta {
    fn default() -> Self {
        KernelMeta {
            profile: ProfileName::Rv64im,
            input_max: 1024,
            output_max: 1024,
            mem_kib: MemSpec::Auto,
            hash: false,
        }
    }
}

impl KernelMeta {
    /// Final container profile byte (ISA bits plus the optional HASH bit).
    pub fn profile_byte(&self) -> u8 {
        let mut b = self.profile.profile_bits();
        if self.hash {
            b |= CALC_PROFILE_HASH;
        }
        b
    }

    // Golden C8: the former `validate` compile-time pre-check of the
    // declared sizes (and the hash profile) is retired — every build path
    // packs under the format cap and the pack/verify stage rejects
    // out-of-range declarations deterministically (`mem_kib out of range`,
    // `io size invalid`, `isa profile not admitted`).

    /// Canonical text form used in the cache key (stable across map
    /// iteration order and comment formatting).
    pub fn cache_key_text(&self) -> String {
        let mem = match self.mem_kib {
            MemSpec::Auto => "auto".to_string(),
            MemSpec::KiB(k) => k.to_string(),
        };
        format!(
            "profile={} input_max={} output_max={} mem_kib={} hash={}",
            self.profile.as_str(),
            self.input_max,
            self.output_max,
            mem,
            self.hash
        )
    }
}

/// Parse the `// fitshc:` header of a kernel source. Only the leading comment
/// block is scanned: blank lines may interleave, `/* ... */` block comments
/// (license headers) are skipped whole, and the first line that is neither
/// blank nor a comment ends the header. Returns the metadata with defaults
/// applied for absent keys.
pub fn parse_kernel_meta(file: &Path, source: &str) -> Result<KernelMeta, String> {
    let mut meta = KernelMeta::default();
    let mut seen: Vec<String> = Vec::new();
    let mut in_block_comment = false;
    for (idx, raw) in source.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        // Inside a block comment: stay until the closing `*/`.
        if in_block_comment {
            if line.contains("*/") {
                in_block_comment = false;
            }
            continue;
        }
        if line.starts_with("/*") {
            if !line.contains("*/") {
                in_block_comment = true;
            }
            continue;
        }
        let Some(comment) = line.strip_prefix("//") else {
            break; // first code line ends the header block
        };
        let body = comment.trim();
        // The legacy `// calc:` marker (pre-name) is a hard error that
        // names the replacement; there is no compatibility window.
        if body.starts_with("calc:") {
            return Err(format!(
                "{}:{}: legacy kernel metadata marker '// calc:' is no longer \
                 accepted; write '// fitshc:' instead (e.g. '// fitshc: profile = rv64im')",
                file.display(),
                idx + 1
            ));
        }
        let Some(kv) = body.strip_prefix("fitshc:") else {
            continue; // ordinary comment line
        };
        let (key, value) = split_kv(kv).ok_or_else(|| {
            format!(
                "{}:{}: malformed '// fitshc:' line: {:?}",
                file.display(),
                idx + 1,
                raw
            )
        })?;
        let line_no = idx + 1;
        if seen.iter().any(|k| k == key) {
            return Err(format!(
                "{}:{}: duplicate '// fitshc:' key '{}'",
                file.display(),
                line_no,
                key
            ));
        }
        match key {
            "profile" => {
                meta.profile = ProfileName::parse(value).ok_or_else(|| {
                    format!(
                        "{}:{}: unknown profile '{}' (expected one of {})",
                        file.display(),
                        line_no,
                        value,
                        ProfileName::ALL
                            .iter()
                            .map(|p| p.as_str())
                            .collect::<Vec<_>>()
                            .join("/")
                    )
                })?;
            }
            "input_max" => {
                meta.input_max = parse_u16(file, line_no, key, value, 0)?;
            }
            "output_max" => {
                meta.output_max = parse_u16(file, line_no, key, value, 1)?;
            }
            "mem_kib" => {
                meta.mem_kib = if value == "auto" {
                    MemSpec::Auto
                } else {
                    let n: u32 = value.parse().map_err(|_| {
                        format!(
                            "{}:{}: mem_kib must be 'auto' or an integer, got {:?}",
                            file.display(),
                            line_no,
                            value
                        )
                    })?;
                    MemSpec::KiB(n)
                };
            }
            "hash" => {
                meta.hash = match value {
                    "true" => true,
                    "false" => false,
                    _ => {
                        return Err(format!(
                            "{}:{}: hash must be true/false, got {:?}",
                            file.display(),
                            line_no,
                            value
                        ));
                    }
                };
            }
            _ => {
                return Err(format!(
                    "{}:{}: unknown '// fitshc:' key '{}' (schema: profile, input_max, output_max, mem_kib, hash)",
                    file.display(),
                    line_no,
                    key
                ));
            }
        }
        seen.push(key.to_string());
    }
    Ok(meta)
}

fn split_kv(kv: &str) -> Option<(&str, &str)> {
    let (k, v) = kv.split_once('=')?;
    let k = k.trim();
    let v = v.trim();
    if k.is_empty() || v.is_empty() {
        return None;
    }
    Some((k, v))
}

fn parse_u16(file: &Path, line_no: usize, key: &str, value: &str, min: u16) -> Result<u16, String> {
    value
        .parse::<u16>()
        .map_err(|_| {
            format!(
                "{}:{}: {} must be an integer in [{}, 65535], got {:?}",
                file.display(),
                line_no,
                key,
                min,
                value
            )
        })
        .and_then(|n| {
            if n < min {
                Err(format!(
                    "{}:{}: {} must be at least {}, got {}",
                    file.display(),
                    line_no,
                    key,
                    min,
                    n
                ))
            } else {
                Ok(n)
            }
        })
}

/// Infer whether a kernel source defines the with-input or the zero-arg
/// form of its entry function (`fitshc run` has no fitsh declaration to
/// ask). This is a light textual scan for the *two accepted shapes* —
/// `fn name(input: &[u8], out: &mut [u8])` and `fn name(out: &mut [u8])` —
/// not a Rust parser; anything else is an error telling the user the two
/// supported signatures (and rustc remains the authority on the build).
pub fn infer_kernel_has_input(source: &str, name: &str) -> Result<bool, String> {
    let Some(params) = find_fn_params(source, name) else {
        return Err(format!(
            "no `fn {name}` found in the kernel source; define \
             `pub fn {name}(input: &[u8], out: &mut [u8]) -> usize` or \
             `pub fn {name}(out: &mut [u8]) -> usize`"
        ));
    };
    let parts = split_top_level_commas(&params);
    let norm = |p: &str| p.replace(char::is_whitespace, "");
    match parts.len() {
        2 => {
            let (a, b) = (norm(&parts[0]), norm(&parts[1]));
            if a.contains("&[u8]") && !a.contains("mut") && b.contains("&mut[u8]") {
                Ok(true)
            } else {
                Err(two_shapes_error(name))
            }
        }
        1 => {
            if norm(&parts[0]).contains("&mut[u8]") {
                Ok(false)
            } else {
                Err(two_shapes_error(name))
            }
        }
        _ => Err(two_shapes_error(name)),
    }
}

fn two_shapes_error(name: &str) -> String {
    format!(
        "kernel function `{name}` does not match a supported signature; expected \
         `pub fn {name}(input: &[u8], out: &mut [u8]) -> usize` or \
         `pub fn {name}(out: &mut [u8]) -> usize`"
    )
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Text of the parameter list of the first `fn <name>(...)` in `source`.
///
/// This is deliberately a small scanner, not a Rust parser: it only has to
/// avoid being fooled by `fn <name>` appearing inside a comment or literal
/// (doc comments are the common case) and must never panic on truncated
/// input. rustc remains the authority on whether the source compiles.
fn find_fn_params(source: &str, name: &str) -> Option<String> {
    let b = source.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                i += 2;
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                i = skip_block_comment(b, i + 2);
                continue;
            }
            b'"' => {
                i = skip_quoted(b, i + 1, b'"');
                continue;
            }
            b'\'' => {
                if let Some(end) = char_literal_end(b, i) {
                    i = end;
                    continue;
                }
                i += 1;
                continue;
            }
            b'r' if b.get(i + 1) == Some(&b'"') || b.get(i + 1) == Some(&b'#') => {
                if let Some(end) = raw_string_end(b, i) {
                    i = end;
                    continue;
                }
            }
            _ => {}
        }
        if b[i] == b'f' && b.get(i + 1) == Some(&b'n') {
            let after = i + 2;
            let keyword_ok = i == 0 || !is_ident_byte(b[i - 1]);
            let name_ok = b.get(after).is_none_or(|&c| !is_ident_byte(c));
            if keyword_ok && name_ok {
                let mut j = after;
                while j < b.len() && b[j].is_ascii_whitespace() {
                    j += 1;
                }
                if b.get(j..)
                    .is_some_and(|rest| rest.starts_with(name.as_bytes()))
                {
                    let end = j + name.len();
                    if b.get(end).is_none_or(|&c| !is_ident_byte(c)) {
                        let mut k = end;
                        while k < b.len() && b[k].is_ascii_whitespace() {
                            k += 1;
                        }
                        if b.get(k) == Some(&b'(') {
                            return capture_params(source, k);
                        }
                    }
                }
            }
        }
        i += 1;
    }
    None
}

fn capture_params(source: &str, open: usize) -> Option<String> {
    let b = source.as_bytes();
    let start = open + 1;
    let mut k = start;
    let mut depth = 1usize;
    while k < b.len() && depth > 0 {
        match b[k] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ => {}
        }
        k += 1;
    }
    (depth == 0).then(|| source[start..k - 1].to_string())
}

fn skip_block_comment(b: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    while i < b.len() && depth > 0 {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            depth += 1;
            i += 2;
        } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_quoted(b: &[u8], mut i: usize, quote: u8) -> usize {
    while i < b.len() {
        if b[i] == b'\\' {
            i = (i + 2).min(b.len());
        } else if b[i] == quote {
            return i + 1;
        } else {
            i += 1;
        }
    }
    b.len()
}

/// End of a character literal at `start`, or `None` when the quote starts a
/// lifetime (no closing quote within a scalar's width).
fn char_literal_end(b: &[u8], start: usize) -> Option<usize> {
    let mut j = start + 1;
    if b.get(j) == Some(&b'\\') {
        j += 2;
        while j < b.len() && b[j] != b'\'' && b[j] != b'\n' {
            j += 1;
        }
    } else {
        // One scalar value is 1..=4 bytes; an escape is wider.
        let limit = (start + 12).min(b.len());
        j += 1;
        while j < limit && b[j] != b'\'' && b[j] != b'\n' {
            j += 1;
        }
    }
    (b.get(j) == Some(&b'\'')).then_some(j + 1)
}

/// End of a raw string starting at the `r` in `r"..."` / `r#"..."#`.
fn raw_string_end(b: &[u8], start: usize) -> Option<usize> {
    let mut j = start + 1;
    let mut hashes = 0usize;
    while b.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    if b.get(j) != Some(&b'"') {
        return None; // `r#ident` raw identifier, not a string
    }
    j += 1;
    while j < b.len() {
        if b[j] == b'"' {
            let mut k = j + 1;
            let mut n = 0usize;
            while n < hashes && b.get(k) == Some(&b'#') {
                n += 1;
                k += 1;
            }
            if n == hashes {
                return Some(k);
            }
        }
        j += 1;
    }
    Some(b.len())
}

/// Split a parameter list on commas that are not nested in brackets.
fn split_top_level_commas(params: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in params.chars() {
        match c {
            '(' | '[' | '{' | '<' => {
                depth += 1;
                cur.push(c);
            }
            ')' | ']' | '}' | '>' => {
                depth -= 1;
                cur.push(c);
            }
            ',' if depth == 0 => out.push(std::mem::take(&mut cur)),
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur);
    }
    out
}

/// Extract the raw source text of `function rv64im <name>(...) { ... }`'s
/// body from a contract source (comment- and string-aware raw scan — the
/// tokenizer drops comments, and the `// fitshc:` metadata lives in them).
fn fitsh_body_source(source: &str, name: &str) -> Option<String> {
    let b = source.as_bytes();
    let n = b.len();
    let mut i = 0usize;
    let decl = format!("rv64im {name}");
    while i < n {
        // skip comments
        if i + 1 < n && b[i] == b'/' && b[i + 1] == b'/' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < n && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(n);
            continue;
        }
        // skip string literals
        if b[i] == b'"' {
            i += 1;
            while i < n && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
            continue;
        }
        // match the word `function` at a boundary
        if i + 8 <= n
            && &b[i..i + 8] == b"function"
            && (i == 0 || !is_word(b[i - 1]))
            && (i + 8 >= n || !is_word(b[i + 8]))
        {
            let rest = &source[i + 8..];
            let trimmed = rest.trim_start();
            if trimmed.starts_with(&decl) {
                let after = &trimmed[decl.len()..];
                if let Some((open, close)) = scan_balanced_braces(after) {
                    // the body text strictly between the braces, so the
                    // leading `// fitshc:` block is the first thing
                    // `parse_kernel_meta` sees
                    return Some(after[open + 1..close].to_string());
                }
            }
        }
        i += 1;
    }
    None
}

fn is_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// Byte indexes `(open, close)` of the first top-level `{`..`}` pair in
/// `s`, or None.
fn scan_balanced_braces(s: &str) -> Option<(usize, usize)> {
    let b = s.as_bytes();
    let mut i = 0usize;
    while i < b.len() && b[i] != b'{' {
        if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    if i == b.len() {
        return None;
    }
    let open = i;
    let mut depth = 1usize;
    i += 1;
    while i < b.len() {
        match b[i] {
            b'/' if i + 1 < b.len() && b[i + 1] == b'/' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i += 1;
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Keys present in a source's leading `// fitshc:` comment block.
fn body_comment_keys(body: &str) -> Vec<String> {
    let mut keys = Vec::new();
    for raw in body.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let Some(comment) = line.strip_prefix("//") else {
            break;
        };
        if let Some(kv) = comment.trim().strip_prefix("fitshc:")
            && let Some((key, _)) = kv.split_once('=')
        {
            keys.push(key.trim().to_string());
        }
    }
    keys
}

/// Build metadata for a native fitsh kernel body: the body's leading
/// `// fitshc:` comment block (same schema as the rust kernels) mapped onto
/// the lowering metadata. Profiles: `rv64im` → uncompressed profile 0,
/// `rv64imc` → the register-banked compressed lowering (profile 2).
pub fn fitsh_body_meta(
    file: &Path,
    source: &str,
    name: &str,
) -> Result<crate::vm::fitshc::Rv64imBodyMeta, String> {
    let mut meta = crate::vm::fitshc::Rv64imBodyMeta::default();
    let Some(body) = fitsh_body_source(source, name) else {
        return Err(format!(
            "{}: rv64im function '{name}' body not found for metadata scan",
            file.display()
        ));
    };
    let km = parse_kernel_meta(file, &body)?;
    // absent `profile` keeps the fitsh-body default (the register-banked
    // compressed lowering); an explicit key maps to the lowering mode
    let has_profile_key = body_comment_keys(&body).contains(&"profile".to_string());
    if has_profile_key {
        meta.mode = match km.profile {
            ProfileName::Rv64im => crate::vm::ir::rv64::Rv64Mode::Im,
            ProfileName::Rv64imc => crate::vm::ir::rv64::Rv64Mode::ImcRemap,
            other => {
                return Err(format!(
                    "{}: fitsh kernel bodies support profiles rv64im/rv64imc (got '{}'); \
                     bitmanip extensions need the rust toolchain",
                    file.display(),
                    other.as_str()
                ));
            }
        };
    }
    meta.input_max = km.input_max;
    meta.output_max = km.output_max;
    meta.mem_kib = match km.mem_kib {
        MemSpec::Auto => 64,
        MemSpec::KiB(n) => n,
    };
    Ok(meta)
}
