//! Transactional artifact publishing (BUILD-TEST-PLAN ): write only when
//! compilation succeeds, roll back to the original artifacts on failure. All
//! writes of one command are first staged in memory as
//! `(target dir, file name, bytes)`; only `commit()` touches the disk — the
//! whole command is one transaction:
//!
//! 1. Stage: recorded in memory only — no directory creation, no file writes
//!    (compile failure → zero change to the artifact dirs, including no new
//!    directories).
//! 2. `commit()`: each target dir gets `.fitshc-txn-<pid>-<nanos>/` (same
//!    filesystem as the target dir, so rename is atomic); new files are
//!    written under `<txn>/new/` first.
//! 3. Publish one by one: if the target already exists, first rename it into
//!    `<txn>/backup/`, then rename the new file from `<txn>/new` onto the
//!    target.
//! 4. Any failure rolls the journal back in reverse: for published targets,
//!    with a backup move the target back into `<txn>/new` and the backup back
//!    onto the target, without a backup delete it; for moved-but-not-yet-
//!    replaced targets, move the backup back onto the target. Remove all txn
//!    directories and return the original error. Dropping without `commit()`
//!    rolls back the same way (staging is memory-only; dropping it rolls
//!    back — zero change on disk).
//! 5. Success: remove the txn directories, backups vanish with them. The
//!    removal itself is best-effort: it happens after all artifacts are
//!    published, and returning Err on its failure would misreport an already
//!    committed state as failed (exit code 1 while the disk is committed), so
//!    it degrades to a stderr warning and the txn dir stays in place per this
//!    module's residue-tolerance design (audit A1 IA-BUILD-12).
//!
//! No crash recovery: a process dying mid-`commit` may leave `.fitshc-txn-*`
//! directories behind; by design they are not cleaned up (the next commit
//! uses a fresh pid+nanos name, so they never interfere).
//!
//! Cross-process concurrency: `commit` takes a per-directory
//! `.fitshc-lock` (create_new + pid). Briefly retry overlapping commits.
//! A live foreign pid still holding the lock after the retry window fails with
//! `target dir locked by another fitshc (pid=…)`; a dead pid is stolen with
//! a warning. Same-input concurrent commits remain acceptable (identical
//! bytes). No distributed lock.
//!
//! Why per-file backup + rename rollback (instead of swapping whole
//! directories): `<target>/<flavor>/` is shared by all units under that root,
//! and replacing the whole directory would wipe other units' artifacts;
//! `--target` may also point at a directory shared with other tools, where
//! deleting the directory would destroy foreign content.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// One in-memory staged write: `(target dir, file name, bytes)`.
struct Staged {
    dir: PathBuf,
    name: String,
    bytes: Vec<u8>,
}

/// Rollback journal of one `commit()`: every rename that already happened,
/// in order; walking it in reverse restores the original state.
enum Op {
    /// Target already moved into `<txn>/backup/`, not yet replaced (moved without replacement).
    BackedUp {
        dir: PathBuf,
        txn: PathBuf,
        name: String,
    },
    /// New file published onto the target. `backup: true` = the original sits in `<txn>/backup/`.
    Published {
        dir: PathBuf,
        txn: PathBuf,
        name: String,
        backup: bool,
    },
}

struct TargetDirLock {
    path: PathBuf,
}

impl TargetDirLock {
    fn acquire(dir: &Path) -> Result<Self, String> {
        fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
        let path = dir.join(".fitshc-lock");
        let started = Instant::now();
        loop {
            match fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(mut f) => {
                    use std::io::Write;
                    write!(f, "{}", std::process::id())
                        .map_err(|e| format!("write {}: {e}", path.display()))?;
                    return Ok(Self { path });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let raw = match fs::read_to_string(&path) {
                        Ok(raw) => raw,
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(format!("read {}: {e}", path.display())),
                    };
                    let pid: u32 = raw.trim().parse().unwrap_or(0);
                    // A peer may still be writing its PID or finishing a short
                    // publish. Retry create_new so a released lock is acquired
                    // atomically. Never wait on a lock we hold ourselves.
                    if pid != std::process::id() && started.elapsed() < Duration::from_millis(250) {
                        std::thread::sleep(Duration::from_millis(2));
                        continue;
                    }
                    if pid != 0 && process_alive(pid) {
                        return Err(format!("target dir locked by another fitshc (pid={pid})"));
                    }
                    eprintln!(
                        "Warning: stealing stale .fitshc-lock in {} (pid={} not running)",
                        dir.display(),
                        pid
                    );
                    if let Err(e) = fs::remove_file(&path) {
                        if e.kind() != std::io::ErrorKind::NotFound {
                            return Err(format!("remove {}: {e}", path.display()));
                        }
                    }
                }
                Err(e) => return Err(format!("create {}: {e}", path.display())),
            }
        }
    }
}

impl Drop for TargetDirLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn process_alive(pid: u32) -> bool {
    Path::new(&format!("/proc/{pid}")).exists()
}

/// A pending transaction of file writes across one or more target
/// directories. Stage everything, then `commit()` — or drop it and nothing
/// was ever written.
pub struct Publish {
    staged: Vec<Staged>,
    /// Target dirs in first-appearance order (commit builds txn dirs by it).
    dirs: Vec<PathBuf>,
    committed: bool,
    /// Test injection: the Nth rename (1-based; backup and publish both
    /// count) simulates an OS failure; `None` = normal behavior.
    #[cfg(test)]
    fail_at_rename: Option<usize>,
    #[cfg(test)]
    renames_done: usize,
    /// Test injection: simulates `remove_dir_all(txn)` failing on the success path (IA-BUILD-12).
    #[cfg(test)]
    fail_remove_txn: bool,
}

impl Default for Publish {
    fn default() -> Self {
        Self::new()
    }
}

impl Publish {
    pub fn new() -> Publish {
        Publish {
            staged: Vec::new(),
            dirs: Vec::new(),
            committed: false,
            #[cfg(test)]
            fail_at_rename: None,
            #[cfg(test)]
            renames_done: 0,
            #[cfg(test)]
            fail_remove_txn: false,
        }
    }

    /// Stage one write: recorded in memory only — no directory creation, no file writes.
    pub fn stage(&mut self, dir: &Path, name: &str, bytes: Vec<u8>) {
        if !self.dirs.iter().any(|d| d == dir) {
            self.dirs.push(dir.to_path_buf());
        }
        self.staged.push(Staged {
            dir: dir.to_path_buf(),
            name: name.to_string(),
            bytes,
        });
    }

    /// Commit: write everything to disk. Any failure rolls the journal back
    /// in reverse and returns the original error; on success the txn dirs
    /// are already removed and the backups gone with them.
    pub fn commit(mut self) -> Result<(), String> {
        // Lock in a consistent order and retain ownership through rollback.
        let mut dirs: Vec<_> = self.dirs.iter().collect();
        dirs.sort_unstable();
        let mut _locks = Vec::with_capacity(dirs.len());
        for dir in dirs {
            _locks.push(TargetDirLock::acquire(dir)?);
        }
        let txn_name = format!(".fitshc-txn-{}-{}", std::process::id(), unix_nanos());
        let mut ops: Vec<Op> = Vec::new();
        let result = self.commit_inner(&txn_name, &mut ops);
        if let Err(err) = result {
            rollback(&ops);
            for dir in &self.dirs {
                let _ = fs::remove_dir_all(dir.join(&txn_name));
            }
            return Err(err);
        }
        for dir in &self.dirs {
            // Post-publish cleanup is best-effort: everything is already on
            // disk, so an error here must not turn a completed commit into a
            // reported failure. The inert `.fitshc-txn-*` residue is
            // tolerated by design (see the module docs).
            if let Err(e) = self.remove_txn_dir(&dir.join(&txn_name)) {
                eprintln!(
                    "Warning: artifacts published, but removing {} failed: {e} \
                     (the directory is inert and can be deleted manually)",
                    dir.join(&txn_name).display()
                );
            }
        }
        self.committed = true;
        Ok(())
    }

    /// Txn dir cleanup; tests may inject failure.
    fn remove_txn_dir(&self, txn: &Path) -> Result<(), String> {
        #[cfg(test)]
        if self.fail_remove_txn {
            return Err(format!("injected txn cleanup failure ({txn:?})"));
        }
        fs::remove_dir_all(txn).map_err(|e| format!("remove {}: {e}", txn.display()))
    }

    fn commit_inner(&mut self, txn_name: &str, ops: &mut Vec<Op>) -> Result<(), String> {
        // Step 2: per target dir, create the txn dirs and write the new
        // files into `<txn>/new/`.
        for dir in &self.dirs {
            fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
            let txn = dir.join(txn_name);
            fs::create_dir_all(txn.join("new"))
                .map_err(|e| format!("create {}: {e}", txn.join("new").display()))?;
            fs::create_dir_all(txn.join("backup"))
                .map_err(|e| format!("create {}: {e}", txn.join("backup").display()))?;
        }
        let staged = std::mem::take(&mut self.staged);
        for f in &staged {
            let new_path = f.dir.join(txn_name).join("new").join(&f.name);
            fs::write(&new_path, &f.bytes)
                .map_err(|e| format!("write {}: {e}", new_path.display()))?;
        }
        // Step 3: publish one by one (backup the old, move the new in).
        for f in &staged {
            let txn = f.dir.join(txn_name);
            let target = f.dir.join(&f.name);
            let backup = txn.join("backup").join(&f.name);
            let mut had_backup = false;
            if target.symlink_metadata().is_ok() {
                self.txn_rename(&target, &backup)?;
                ops.push(Op::BackedUp {
                    dir: f.dir.clone(),
                    txn: txn.clone(),
                    name: f.name.clone(),
                });
                had_backup = true;
            }
            let new_path = txn.join("new").join(&f.name);
            self.txn_rename(&new_path, &target)?;
            ops.push(Op::Published {
                dir: f.dir.clone(),
                txn: txn.clone(),
                name: f.name.clone(),
                backup: had_backup,
            });
        }
        Ok(())
    }

    /// rename with the `#[cfg(test)]` failure-injection counter (backup and
    /// publish renames both count).
    fn txn_rename(&mut self, from: &Path, to: &Path) -> Result<(), String> {
        #[cfg(test)]
        {
            self.renames_done += 1;
            if self.fail_at_rename == Some(self.renames_done) {
                return Err(format!("injected failure at rename #{}", self.renames_done));
            }
        }
        fs::rename(from, to)
            .map_err(|e| format!("rename {} -> {}: {e}", from.display(), to.display()))
    }
}

/// Step 4: roll back every rename in the journal, in reverse.
fn rollback(ops: &[Op]) {
    for op in ops.iter().rev() {
        match op {
            Op::BackedUp { dir, txn, name } => {
                // Moved without replacement: the backup IS the original; move it back onto the target.
                let _ = fs::rename(txn.join("backup").join(name), dir.join(name));
            }
            Op::Published {
                dir,
                txn,
                name,
                backup,
            } => {
                let target = dir.join(name);
                if *backup {
                    // Published: move the target back into `<txn>/new`, then the backup back onto the target.
                    let _ = fs::rename(&target, txn.join("new").join(name));
                    let _ = fs::rename(txn.join("backup").join(name), &target);
                } else {
                    let _ = fs::remove_file(&target);
                }
            }
        }
    }
}

impl Drop for Publish {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        // Dropped without commit: staging is memory-only; discarding it rolls back (zero change on disk).
        self.staged.clear();
        self.dirs.clear();
    }
}

fn unix_nanos() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0)
}
