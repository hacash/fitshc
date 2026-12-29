//! `fitshc test`: the TEST frontend runner entry (`*.test.fitsh`).

use super::*;
use serde_json::{Value, json};
use std::fs;

#[derive(Debug)]
struct TestArgs {
    file: String,
    state: Option<String>,
    bless: bool,
    locked: bool,
    json: bool,
    debug_mode: bool,
    junit: Option<String>,
    help: bool,
    prune: bool,
    selectors: Vec<String>,
    guards: fitshc::testrt::GuardConfig,
    assert_as_require_line: Option<bool>,
    require_as_assert: Option<bool>,
    verbose: bool,
    /// C4 / C7: `--guard-level <0-3|L0-L3>` — the guard level every
    /// deployed contract compiles at (and the lock header pins). `None` =
    /// fitsh.toml `[test] guard_level`, else the compiler default L2.
    guard_level: Option<fitshc::vm::lang::syntax::GuardLevel>,
    ignore_lock_height: bool,
    /// PLAN §value level 4: `--addr Name=address` (CONTRACT addresses only) and
    /// `--const NAME=VAL` (parsed through the ONE literal grammar).
    cli: fitshc::testrt_front::RunOverrides,
    /// print `[addr]` toml fragment after a green run.
    emit_addr: bool,
    /// merge contract addresses into the nearest fitsh.toml `[addr]`.
    write_addr: bool,
}

fn parse_test_args(
    args: &[String],
    policy: &chain_policy::ChainPolicy,
) -> Result<TestArgs, String> {
    let mut me = TestArgs {
        file: String::new(),
        state: None,
        bless: false,
        locked: false,
        ignore_lock_height: false,
        json: false,
        // Default debug (assert-line receipts); pass `--release` to match deploy bytes.
        debug_mode: true,
        junit: None,
        help: false,
        prune: false,
        selectors: Vec::new(),
        guards: fitshc::testrt::GuardConfig::default(),
        assert_as_require_line: None,
        require_as_assert: None,
        verbose: false,
        guard_level: None,
        cli: fitshc::testrt_front::RunOverrides::default(),
        emit_addr: false,
        write_addr: false,
    };
    let mut i = 0;
    let mut saw_debug = false;
    let mut saw_release = false;
    while i < args.len() {
        let a = &args[i];
        let guard_value = |args: &[String], i: &mut usize, what: &str| -> Result<u64, String> {
            *i += 1;
            args.get(*i)
                .and_then(|v| v.parse::<u64>().ok())
                .ok_or_else(|| format!("missing/invalid value for {what}"))
        };
        match a.as_str() {
            "--state" => {
                i += 1;
                me.state = Some(args.get(i).cloned().ok_or("missing value for --state")?);
            }
            // PLAN §value level 4: CLI overrides above state.json / fitsh.toml.
            "--addr" => {
                i += 1;
                let v = args.get(i).cloned().ok_or("missing value for --addr")?;
                me.cli.parse_addr_arg(&v, policy)?;
            }
            "--const" => {
                i += 1;
                let v = args.get(i).cloned().ok_or("missing value for --const")?;
                me.cli.parse_const_arg(&v, policy)?;
            }
            "--ignore-lock-height" => me.ignore_lock_height = true,
            "--bless" => me.bless = true,
            "--locked" => me.locked = true,
            "--json" => me.json = true,
            "--emit-addr" => me.emit_addr = true,
            "--write-addr" => me.write_addr = true,
            "--debug" => {
                saw_debug = true;
                me.debug_mode = true;
            }
            "--release" => {
                saw_release = true;
                me.debug_mode = false;
            }
            "--verbose" | "-v" => me.verbose = true,
            "--junit" => {
                i += 1;
                me.junit = Some(args.get(i).cloned().ok_or("missing value for --junit")?);
            }
            // help is a flag of its own on the test subcommand (the
            // command used to answer `unknown flag '--help'` and exit 1).
            "--help" | "-h" => me.help = true,
            // contract assert/abort source-line receipts.
            "--assert-as-require-line" => me.assert_as_require_line = Some(true),
            "--no-assert-as-require-line" => me.assert_as_require_line = Some(false),
            "--require-as-assert" => me.require_as_assert = Some(true),
            "--no-require-as-assert" => me.require_as_assert = Some(false),
            // C4 / C7: the test track's guard level (build/verify
            // take the same flag through CommonArgs). `--guard-level` wins
            // over fitsh.toml `[test] guard_level`; neither present → the
            // compiler default L2.
            "--guard-level" => {
                let v = args
                    .get(i + 1)
                    .cloned()
                    .ok_or("missing value for --guard-level")?;
                i += 1;
                me.guard_level = Some(
                    fitshc::vm::lang::syntax::GuardLevel::parse(&v)
                        .ok_or_else(|| format!("--guard-level expects 0-3 or L0-L3, got '{v}'"))?,
                );
            }
            // `--bless --prune` = the old whole-write law.
            "--prune" => me.prune = true,
            "--sandbox-gas" => {
                let gas = guard_value(args, &mut i, "--sandbox-gas")?;
                // gas_budget is an i64 downstream; a bare cast used to wrap
                // u64::MAX into -1 and instantly exhaust the sandbox budget.
                // Reject anything past i64::MAX at the parse surface.
                if gas > i64::MAX as u64 {
                    return Err(format!(
                        "--sandbox-gas {gas} exceeds the i64 gas budget (max {})",
                        i64::MAX
                    ));
                }
                me.guards.gas_budget = gas as i64;
            }
            "--message-max" => {
                me.guards.message_max = guard_value(args, &mut i, "--message-max")? as usize;
            }
            "--blob-max" => {
                me.guards.blob_max = guard_value(args, &mut i, "--blob-max")? as usize;
            }
            "--dispatch-cap" => {
                me.guards.dispatch_cap = guard_value(args, &mut i, "--dispatch-cap")?;
            }
            other if other.starts_with("--") => {
                return Err(format!("unknown flag '{other}' for `fitshc test`"));
            }
            _ => {
                // only a path claims the <file.fitsh> slot. Without
                // a file argument the rest are selectors (`section::name`,
                // `[a, b]` lists) — the entry comes from [project] main.
                if me.file.is_empty() && fitshcfg::arg_claims_file(a) {
                    me.file = a.clone();
                } else {
                    me.selectors.push(a.clone());
                }
            }
        }
        i += 1;
    }
    // `--help` wins over every other check (no file is required).
    if me.help {
        return Ok(me);
    }

    if me.bless && me.locked {
        return Err("--bless and --locked are mutually exclusive".to_string());
    }
    if saw_debug && saw_release {
        return Err("--debug and --release are mutually exclusive".to_string());
    }
    if me.prune && !me.bless {
        return Err(
            "--prune only applies to --bless (the old whole-write law; a \
                    selector-scoped --bless merges by default)"
                .to_string(),
        );
    }
    Ok(me)
}

/// `fitshc test --help`: the flag surface of the test subcommand.
fn test_usage() {
    println!(
        "fitshc test — run a `*.test.fitsh` entry (lock file `--bless`/`--locked`)\n\
         \n\
         USAGE:\n\
         \x20   fitshc test <file.test.fitsh> [selectors...] [flags]\n\
         \x20   fitshc test <dir> [selectors...] [flags]     pack dir: [test] files, else *.test.fitsh\n\
         \x20   fitshc test [selectors...] [flags]           [test] files / pack glob / [project] main\n\
         \n\
         SELECTORS:\n\
         \x20   section::root                                 run only this test root\n\
         \x20   [section::a, section::b]                      run a list of roots\n\
         \x20   Any other selector form is an explicit error (never a silent full run).\n\
         \n\
         SECTION DSL (one parser shared by test / call / gas):\n\
         \x20   debug <Section> {{ ... }}   declare accounts, libraries, constants,\n\
         \x20     macros, includes, deployments and functions.\n\
         \x20   deploy <name> = {{ src/by/gas_max/construct }}\n\
         \x20     src accepts a stem (tries X.fitsh, then X.code) or a file path.\n\
         \x20     Deployments run in order before the test roots.\n\
         \x20   Root hooks: test.set_hac / set_sat / set_asset / set_diamonds /\n\
         \x20     set_storage / advance / advance_to\n\
         \x20   test.view(target, name_or_selector, ...) accepts a UTF-8 name or\n\
         \x20     a raw four-byte selector.\n\
         \x20   test.expect_log([receipt,] sender?, topic?, contains?) limits\n\
         \x20     the search to the given receipt when specified.\n\
         \x20   test.fee(<Amount>) accepts Nhac, h<N>, integer zhu or bytes from\n\
         \x20     zhu_to_hac / unit_to_hac.\n\
         \x20   test.fail_stage(r), fail_code, fail_cause, fail_kind, fail_value\n\
         \x20     and fail_host inspect the structured failure of a receipt.\n\
         \x20   `call` / `gas` read the same sections and auto-deploy a bare-name\n\
         \x20     dependency the source did not list (--deploy Name=path extras ride\n\
         \x20     after the sections' steps)\n\
         \n\
         FLAGS:\n\
         \x20   --state <file>       chain state JSON (default: fitsh.toml [test] state)\n\
         \x20   --addr Name=addr     inherit/library CONTRACT address override (repeatable;\n\
         \x20                        above state.json addr / fitsh.toml [addr])\n\
         \x20   --const NAME=VAL     const override: true|false, decimal integer, readable\n\
         \x20                        address, or 0x-hex bytes (repeatable; above [const])\n\
         \x20   --ignore-lock-height  skip lock header height when comparing\n\
         \x20   --bless              write the lock file (selector-scoped = merge); a\n\
         \x20                        failed root keeps its old entry and is counted as\n\
         \x20                        `, N not blessed` (exit stays nonzero)\n\
         \x20   --bless --prune      whole-write law (the lock holds exactly this run,\n\
         \x20                        failed roots included in the drop)\n\
         \x20   --locked             require the lock to match; a test absent from the\n\
         \x20                        lock is an error (CI guard)\n\
         \x20   --json               stdout carries one JSON document only (logs, lint\n\
         \x20                        and file headers go to stderr)\n\
         \x20   --debug              debug flavor (default; assert-line receipts; <.lock>)\n\
         \x20   --release            release flavor (same as build/deploy; <.release.lock>;\n\
         \x20                        the fitsh.toml reads stay debug-overlay anchored)\n\
         \x20   --verbose            print log()/reverted receipts live\n\
         \x20   --junit <path>       one JUnit XML for the whole run (one <testsuite>\n\
         \x20                        per file; a lock mismatch is a `lock` failure\n\
         \x20                        case, a file-level error an <error> case)\n\
         \x20   --assert-as-require-line / --no-assert-as-require-line\n\
         \x20   --require-as-assert / --no-require-as-assert\n\
         \x20   --guard-level <L>    runtime guard level 0-3 / L0-L3. Overrides\n\
         \x20                        fitsh.toml [test] guard_level (default L2).\n\
         \x20                        A lock with a different level fails comparison.\n\
         \x20   --sandbox-gas <n>    orchestration instruction budget (default 2^30)\n\
         \x20   --message-max <n>    message entry cap in bytes (default 255)\n\
         \x20   --blob-max <n>       blob entry cap in bytes (default 65535)\n\
         \x20   --dispatch-cap <n>   orchestration dispatch cap (default 10000)\n\
         \n\
         JSON REPORT: {{files: [{{file, passed, failed, lock_mismatch, error,\n\
         \x20   roots: [{{id, ok, failure}}], lock?, not_blessed?}}], passed, failed,\n\
         \x20   lock_mismatch, errors, not_blessed?}}  — a single file has the same\n\
         \x20   shape (one `files` entry). `lock` appears when a bless wrote the lock;\n\
         \x20   `not_blessed` only when a bless withheld failed roots.\n\
         \n\
         RELATED (read-only tools):\n\
         \x20   fitshc gas-report <lock|dir>...   aggregate the locked gas buckets\n\
         \n\
         EXIT: 0 when every root passes, the lock matches and no file failed; 1 otherwise.\n\
         \x20   Default flavor is debug (`<file>.lock`).\n\
         \x20   `--release` uses `<file>.release.lock` (align with build/deploy bytes).\n\
         \x20   --emit-addr           print [addr] toml fragment of deployed contracts\n\
         \x20   --write-addr          merge those into the nearest fitsh.toml [addr]"
    );
}

/// T1 : `cmd_test` is the single render site for a
/// whole run. Each file produces a `FileReport`; the plain-text surface
/// renders per file (streaming, same shapes as before), the `--json`
/// document and the `--junit` report render ONCE for the whole run. Exit
/// code: any root failure, lock mismatch or file-level error is nonzero.
pub(super) fn cmd_test(args: &[String], policy: &chain_policy::ChainPolicy) -> Result<(), String> {
    let targs = parse_test_args(args, policy)?;
    if targs.help {
        test_usage();
        return Ok(());
    }
    // Pack-aware: a directory or omitted file expands via `[test] files`
    // (else `*.test.fitsh` next to the toml). A single `*.test.fitsh` is
    // unchanged. `[project] main` is only a fallback when it is itself a
    // test file.
    let cli = if targs.file.is_empty() {
        None
    } else {
        Some(Path::new(&targs.file))
    };
    let targets = fitshcfg::resolve_test_targets(cli, policy)?;
    let multi = targets.len() > 1;
    let mut reports: Vec<fitshc::testrt::FileReport> = Vec::new();
    for entry in &targets {
        // `==== file ====` header: stdout in plain mode, stderr under
        // `--json` (stdout carries only the report document).
        if multi {
            let header = format!("======== {} ========", entry.display());
            if targs.json {
                eprintln!("{header}");
            } else {
                println!("{header}");
            }
        }
        // IA-TESTRT-01 / shared `resolve_run_policy` — toml stays Debug-
        // anchored; `--debug`/`--release` only flip artifact/lock + assert
        // default. State path still uses the Debug overlay.
        let flavor = fitshcfg::TomlFlavor::Debug;
        let state_path = resolve_state_arg(entry, &targs.state, flavor, policy)?;
        // `--release` → Some(false); default/`--debug` → None (shared
        // default_debug_overlay=true yields overlay_debug=true).
        let flavor_debug = (!targs.debug_mode).then_some(false);
        let run_policy = resolve_run_policy(
            entry,
            flavor_debug,
            true, // test default Debug overlay (IA-TESTRT-01)
            targs.guard_level,
            targs.assert_as_require_line,
            targs.require_as_assert,
            policy,
        )?;
        let report = fitshc::testrt::run_test_file(
            entry,
            fitshc::testrt::TestRtOptions {
                state: state_path.map(PathBuf::from),
                bless: targs.bless,
                locked: targs.locked,
                ignore_lock_height: targs.ignore_lock_height,
                debug_mode: targs.debug_mode,
                guards: targs.guards.clone(),
                selectors: targs.selectors.clone(),
                json: targs.json,
                prune: targs.prune,
                assert_lines: run_policy.assert_lines,
                require_as_assert: run_policy.require_as_assert,
                // C4 / C7: the run's guard level (CLI >
                // `[test] guard_level` > L2) — the deployed contracts
                // compile at it and the lock header pins it.
                guard_level: run_policy.guard_level,
                verbose: targs.verbose,
                cli: targs.cli.clone(),
            },
            policy,
        );
        if !targs.json {
            render_plain_report(&report);
        }
        reports.push(report);
    }
    // one JSON document for the whole run — top level `files` plus the
    // totals; a single file is the same shape (one entry in `files`).
    if targs.json {
        let files: Vec<Value> = reports
            .iter()
            .map(|r| {
                let roots: Vec<Value> = r
                    .roots
                    .iter()
                    .map(|o| {
                        json!({
                            "id": o.id,
                            "ok": o.ok,
                            "failure": o.failure.clone().unwrap_or_default(),
                        })
                    })
                    .collect();
                let mut doc = json!({
                    "file": r.file,
                    "passed": r.passed,
                    "failed": r.failed,
                    "lock_mismatch": r.lock_mismatches.len(),
                    "error": r.error,
                    "roots": roots,
                });
                if r.lock_written {
                    doc["lock"] = json!(r.lock_path.display().to_string());
                }
                // present only when a bless withheld
                // failed roots (the shape stays byte-stable otherwise).
                if r.not_blessed > 0 {
                    doc["not_blessed"] = json!(r.not_blessed);
                }
                doc
            })
            .collect();
        let mut doc = json!({
            "files": files,
            "passed": reports.iter().map(|r| r.passed).sum::<usize>(),
            "failed": reports.iter().map(|r| r.failed).sum::<usize>(),
            "lock_mismatch": reports.iter().map(|r| r.lock_mismatches.len()).sum::<usize>(),
            "errors": reports.iter().filter(|r| r.error.is_some()).count(),
        });
        // total of withheld failed roots (only when
        // non-zero — the green-run document shape stays byte-stable).
        let not_blessed: usize = reports.iter().map(|r| r.not_blessed).sum();
        if not_blessed > 0 {
            doc["not_blessed"] = json!(not_blessed);
        }
        println!("{}", serde_json::to_string_pretty(&doc).unwrap_or_default());
    }
    // one JUnit document for the whole run — one `<testsuite>` per file
    // (the old per-file write let the last file overwrite the report).
    if let Some(path) = &targs.junit {
        let suites: Vec<fitshc::junit::Suite> = reports
            .iter()
            .map(|r| fitshc::junit::Suite {
                name: r.file.clone(),
                cases: r
                    .roots
                    .iter()
                    .map(|o| fitshc::junit::Case {
                        id: o.id.clone(),
                        failure: o.failure.clone(),
                        time_ms: o.time_ms,
                    })
                    .collect(),
                lock_failure: if r.lock_mismatches.is_empty() {
                    None
                } else {
                    Some(r.lock_mismatches.join("\n"))
                },
                error: r.error.clone(),
                time_ms: r.elapsed_ms,
            })
            .collect();
        let xml = fitshc::junit::render(&suites);
        fs::write(path, xml).map_err(|e| format!("write {path}: {e}"))?;
    }
    // exit rule: any root failure, lock mismatch or file-level error
    // fails the run (nonzero), exactly the old contract.
    let bad: Vec<&str> = reports
        .iter()
        .filter(|r| !r.ok())
        .map(|r| r.file.as_str())
        .collect();
    if !bad.is_empty() {
        // A failed run never writes fitsh.toml.
        return Err(format!(
            "{} of {} test file(s) failed: {}",
            bad.len(),
            targets.len(),
            bad.join(", ")
        ));
    }
    if targs.emit_addr || targs.write_addr {
        let mut merged = std::collections::BTreeMap::<String, String>::new();
        for r in &reports {
            for (n, a) in &r.contract_addrs {
                merged.insert(n.clone(), a.clone());
            }
        }
        if merged.is_empty() {
            eprintln!("fitshc: --emit-addr/--write-addr: no contract addresses in this run");
        } else {
            let fragment = render_addr_toml(&merged);
            if targs.emit_addr {
                println!("{fragment}");
            }
            if targs.write_addr {
                write_addr_into_toml(&merged, policy)?;
            }
        }
    }
    Ok(())
}

fn render_addr_toml(addrs: &std::collections::BTreeMap<String, String>) -> String {
    let mut out = String::from("[addr]\n");
    for (n, a) in addrs {
        out.push_str(&format!("{n} = \"{a}\"\n"));
    }
    out
}

fn write_addr_into_toml(
    addrs: &std::collections::BTreeMap<String, String>,
    policy: &chain_policy::ChainPolicy,
) -> Result<(), String> {
    let cwd = env::current_dir().map_err(|e| format!("current dir: {e}"))?;
    let fcfg = fitshcfg::load(&cwd, policy)?;
    let path = fcfg
        .path
        .clone()
        .ok_or("--write-addr needs a fitsh.toml above the cwd (none found)")?;
    let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let mut doc: toml::Value = text
        .parse()
        .map_err(|e| format!("parse {}: {e}", path.display()))?;
    let table = doc
        .as_table_mut()
        .ok_or("fitsh.toml root must be a table")?;
    let addr_tbl = table
        .entry("addr".to_string())
        .or_insert_with(|| toml::Value::Table(toml::map::Map::new()));
    let addr_map = addr_tbl.as_table_mut().ok_or("[addr] must be a table")?;
    for (n, a) in addrs {
        if let Some(old) = addr_map.get(n).and_then(|v| v.as_str()) {
            if old != a {
                println!("[addr] {n}: \"{old}\" → \"{a}\"");
            }
        } else {
            println!("[addr] {n}: (new) \"{a}\"");
        }
        addr_map.insert(n.clone(), toml::Value::String(a.clone()));
    }
    let out = toml::to_string_pretty(&doc).map_err(|e| format!("serialize fitsh.toml: {e}"))?;
    fs::write(&path, out).map_err(|e| format!("write {}: {e}", path.display()))?;
    println!("Updated {}", path.display());
    Ok(())
}

/// Plain-text rendering of one file's report (the exact
/// old shapes — `id ... ok (Nms)` lines, `lock file written` / mismatch
/// details, the `--- N passed, M failed, K lock mismatch` summary and the
/// `finished in` total). A file-level error prints on stderr only (the run
/// never produced comparable roots, so there are no id lines or summary).
fn render_plain_report(report: &fitshc::testrt::FileReport) {
    if let Some(err) = &report.error {
        eprintln!("{err}");
        return;
    }
    for root in &report.roots {
        let status = if root.ok {
            "ok".to_string()
        } else {
            format!("FAILED: {}", root.failure.clone().unwrap_or_default())
        };
        println!("{} ... {} ({}ms)", root.id, status, root.time_ms);
    }
    if report.lock_written {
        println!("lock file written: {}", report.lock_path.display());
    } else if !report.lock_mismatches.is_empty() {
        for p in &report.lock_mismatches {
            eprintln!("lock mismatch: {p}");
        }
    }
    println!(
        "--- {} passed, {} failed, {} lock mismatch{}",
        report.passed,
        report.failed,
        report.lock_mismatches.len(),
        // a bless that withheld failed roots notes the
        // count in the summary (only appears when it is non-zero — the
        // green-run shape of this line stays byte-stable).
        if report.not_blessed > 0 {
            format!(", {} not blessed", report.not_blessed)
        } else {
            String::new()
        }
    );
    println!("finished in {:.3}s", report.elapsed_ms as f64 / 1000.0);
}
