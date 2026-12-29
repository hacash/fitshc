//! Read an existing baseline once, then either compare or merge the selected
//! roots. A failed read or parse never turns an existing lock into an empty one.
use super::{TestRtOptions, backend::entry_base_id};
use crate::lockfile::{LockFile, compare_ex, merge_selected};
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::path::Path;

pub(super) fn compare_or_bless_lock(
    current: &LockFile,
    path: &Path,
    opts: &TestRtOptions,
    selected: Option<&BTreeSet<String>>,
    failed: &BTreeSet<String>,
) -> Result<(Vec<String>, bool), String> {
    let mut locked = match std::fs::read_to_string(path) {
        Ok(text) => LockFile::parse(&text).map_err(|e| format!("{}: {e}", path.display()))?,
        Err(e) if e.kind() == io::ErrorKind::NotFound && opts.bless => {
            LockFile::new(current.header.clone())
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Ok((
                vec![format!(
                    "no lock file at {} — run with --bless to create it",
                    path.display()
                )],
                false,
            ));
        }
        Err(e) => return Err(format!("read {}: {e}", path.display())),
    };
    if opts.bless {
        let merged = merge_selected(current, &locked, selected, failed, opts.prune);
        // One header describes every root. Do not relabel retained entries if
        // only a subset was run successfully under a different guard policy.
        let retains_old = !opts.prune
            && locked.entries.iter().any(|entry| {
                let base = entry_base_id(&entry.id);
                failed.contains(base) || selected.is_some_and(|ids| !ids.contains(base))
            });
        if retains_old && current.header.params_hash != locked.header.params_hash {
            return Err(format!(
                "{}: lock parameters changed. Re-run all roots successfully with --bless to migrate the lock.",
                path.display()
            ));
        }
        if retains_old && current.header.guard_level != locked.header.guard_level {
            return Err(format!(
                "{}: lock guard {} differs from {}. Re-run all roots successfully with --bless to change the guard level.",
                path.display(),
                locked.header.guard_level.name(),
                current.header.guard_level.name()
            ));
        }
        write_lock(path, &merged.render()).map_err(|e| format!("write {}: {e}", path.display()))?;
        return Ok((Vec::new(), true));
    }
    if let Some(bases) = selected {
        locked
            .entries
            .retain(|entry| bases.contains(entry_base_id(&entry.id)));
    }
    Ok((
        compare_ex(current, &locked, opts.locked, opts.ignore_lock_height),
        false,
    ))
}

/// Publish the whole file in one rename, including when the old one is large.
fn write_lock(path: &Path, text: &str) -> io::Result<()> {
    let dir = path.parent().unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    if let Ok(existing) = path.metadata() {
        tmp.as_file().set_permissions(existing.permissions())?;
    }
    tmp.write_all(text.as_bytes())?;
    tmp.flush()?;
    tmp.persist(path)?;
    Ok(())
}
