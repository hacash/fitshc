# fitshc

Pass `--address-policy MASK:ACCOUNT:CONTRACT:SCRIPT` before the command.
The decimal mask admits version `v` when bit `v` is set. The three explicit
role versions must all be admitted. For the examples below, use this Bash
function to select the mainnet mapping explicitly. Substitute your chain's
values for other deployments (for example, `896:7:8:9`).

The CLI selects the low-address reservation rule for the explicit signing version. Library users may supply custom signer and VM rules. Test locks include both policy identities. To migrate a lock that omits these values, run the complete suite under the chosen policies with `--bless` and review the diff. Partial runs cannot change the policy of retained entries.

```bash
fitshc() { command fitshc --address-policy 35:0:1:5 "$@"; }
```

Compile FitSH contracts and lockscripts, run tests on a local development
chain, inspect artifacts and prepare unsigned transaction packages.

### Returning a recoverable rejection

The standalone statement `revert` compiles to `return true`. It returns from the current function. An ordinary caller receives the boolean as data. At a MainCall, Payable, Permit or P2SH entry, an enclosing AST may catch that result. For example, `if expired { revert } return 0` lets the AST try another branch when the offer has expired.

Integer `return 1` and other nonzero integers now fault. Rejected Construct, Change, Append and Deferred results always fault. Existing success values are unchanged. Escape an identifier named `revert` with backticks.

- [Tutorial](TUTORIAL.md) walks through a project from the first build to a local test.
- [CLI reference](CLI.md) documents project configuration, commands, kernel
  resolution, verification and caching.
- [IR architecture](IR-ARCHITECTURE.md) covers FitIR, VmIR, code generation and decompilation.
- [Diagnostics](DIAGNOSTICS.md) explains compiler and test failures.
- [Complete FitSH regression suite](../fullnodetest/scripts/fitshc-regression.sh) runs the compiler, both AOT configurations, diagnostic checks and read-only baselines.
- [Compatibility corpus](../fullnodetest/fitshc-tests/README.md) covers 122 contract tests and 60 Rust integration suites.
- [State schema](schema/state.schema.json) describes the simulator input.

The default `execute` feature selects the complete `cli`. Select smaller builds
with `--no-default-features` and the features below.

| Feature | Capability |
| --- | --- |
| `build` | Static CLI for `build`, `verify`, `check`, `fmt`, `fn`, `show`, `pack`, `image` and `gas-report`. No execution engine, account signing or network client. |
| `deploy` | Offline unsigned transactions, contract edits and quote parsing. The library skips the compiler. Combine with `build` to enable the `deploy` and `update` commands. |
| `online-quote` | Adds HTTP quote requests to `deploy`. Select this feature when migrating code that calls `fetch_quote`, `fetch_update_quote` or `http_get`. |
| `simulation` | Adds local HVM and development chain execution to `build`. |
| `offline-cli` | All commands with local simulation. Set `[deploy] protocol_cost` for offline deployment and updates. |
| `cli` | Full command set, including simulation, deployment and online quotes. |

For a standalone builder, run
`cargo build --locked -p fitshc --no-default-features --features build --bin fitshc`.
Run the resulting executable with `build` in a project containing `fitsh.toml`.
The compiler alone is available as `fitsh-compiler`.

To distribute the static compiler and builder, run
`python3 scripts/export_build.py /tmp/static-fitsh` with Python 3.11+ and a new output path.
The export includes a reduced workspace and lockfile. Build it with
`cargo build --locked --manifest-path /tmp/static-fitsh/Cargo.toml --bin fitshc`.
Cargo still needs registry crates or a populated local cache.
`python3 ../fullnodetest/scripts/check-build.py` compiles that export in a temporary directory,
compares contract and lockscript bytes against the full CLI in both flavors,
and verifies the artifacts with the exported tool.

For the development workspace, keep `protocol`, `hvm`, `kit`, `mainnet` and `base` in sibling checkouts. Run these
commands from the `fitshc` repository root.

```bash
cargo build --locked --release -p fitshc
target/release/fitshc --help
target/release/fitshc init demo
(cd demo && ../target/release/fitshc build && ../target/release/fitshc test)
python3 ../fullnodetest/scripts/test-workspace.py fitshc test --workspace
bash scripts/check-ir-graph.sh
python3 ../fullnodetest/scripts/check-build.py
```

`--features close-rv64-aot` disables the native RV64 execution backend.
On Linux, `./release.sh` packages the binary as `dist/hacash_fitshc_ubuntu`.

## Verification

On x86-64 the VM and CLI run the RV64 interpreter and native backend
and compare their observations. Other architectures use the interpreter.
A sandbox that reaches its execution deadline returns the timeout directly.

The [integration runner](../fullnodetest/fitshc-tests/README.md) uses the production CLI entry
point. The compatibility fixtures and integration tests live in the sibling fullnodetest checkout. For an
additional byte comparison against a reference executable, run

```bash
python3 ../fullnodetest/scripts/compare_cli.py /path/to/reference/fitshc target/release/fitshc
```

This checks that the reference commands and documented flags are present,
then builds the same project twice with each executable using isolated
caches. The script matches deployment timestamps, then checks the entire
unsigned transaction and submit package. For the reference manifest only,
it resolves dependency paths and fills a missing cached dependency list from
the first build. It reports these normalizations separately. The current
compiler must produce identical build files with and without cache hits.

## Development chain

Both the persistent development chain and the simulation runtime execute
FitSH contracts through HVM. Compile contracts with `fitshc build` and use
`fitshc test` for simulations. The old `compile "pay 1"` and `hosts` example
commands have been removed. Start with a fresh development database when
upgrading from the old instruction format.

## Selecting another HVM network in Rust

The CLI keeps its mainnet host preset. Changing the address policy alone does
not select a different host ABI. See the [two-chain example](../fullnodetest/tools/derived/hvm/src/lib.rs)
and its [execution bindings](../fullnodetest/tools/derived/hvm/src/live.rs).

1. Publish a static `vmwire::catalog::HostInterface` with a chain ID, revision,
   call numbers, names, input encoding and result types. Pin the expected
   `HostVersion` independently in the application. Identical bytes may refer
   to different calls on different chains. Raw bindings retain the existing
   packed byte convention. Typed declarations express the argument layout.
2. Use `fitsh_compiler::lang::bytecode_for` for snippets and
   `fitsh_compiler::fitshc::compile_for` for contracts. Enable the optional
   `deploy-action` feature for `deploy_for` to emit an unsigned kind-40
   action with the supplied cost, nonce and constructor arguments.
   `check_deployment` can recheck a linked contract against the pinned
   interface. Pricing, permissions and admission are checked by the chain.
3. Use `fitsh_view::rt::disassemble_bytecode_for` and
   `hacash_sdk::vm::code_for` for offline inspection. Unknown numbers
   stay unknown. The compiler and reader do not need a running node.
4. For simulation, depend on devchain with `default-features = false` and
   `features = ["execute"]`. Implement `configured::DevSpec` for your action
   and prelude types, network parameters and host policies. Bind implementations
   for both normal execution and diagnostics. `configured::Network` supports
   a persistent engine and `SimChainFor::for_network` provides local simulation.
   The probe runs against a disposable state layer. Host declarations alone
   never grant runtime permission.
