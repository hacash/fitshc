# fitsh-compiler

The standalone FitSH compiler uses common types, codecs and compiler libraries. Tests bind runtime and mainnet calls. The default `compiler` feature compiles complete contracts.

```rust
# #[cfg(feature = "compiler")]
# {
use field::Encode;
use fitsh_compiler::fitshc::compile;

let source = "pragma fitsh 1.0.0\ncontract Example { function external answer() -> u64 { return 42 } }";
let chain = chain_policy::ChainPolicy::from_bits(896, chain_policy::Signer::Version(7)).unwrap();
let policy = hvm_address::VmPolicy::bind_versions(chain, 8, 9).unwrap();
let (contract, maps, name) = compile(source, &policy)?;
let bytes = contract.into_sto().encode();
# }
# Ok::<(), sys::Error>(())
```

For function bodies, select `--no-default-features --features syntax`. The same FitIR can produce executable bytes or encoded on-chain IR.

```rust
# #[cfg(feature = "syntax")]
# {
use fitsh_compiler::{convert_ir_to_runtime_bytecode, ir, lang};

let chain = chain_policy::ChainPolicy::from_bits(896, chain_policy::Signer::Version(7)).unwrap();
let policy = hvm_address::VmPolicy::bind_versions(chain, 8, 9).unwrap();
let body = lang::lang_to_irnode("return 42", &policy).unwrap();
let (bytes, _) = ir::emit_with_map(&body).unwrap();
let encoded = ir::encode_body(&body).unwrap();
assert_eq!(bytes, convert_ir_to_runtime_bytecode(&encoded).unwrap());
# }
```

IR construction and lowering are available with optional features disabled. This example checks that lifting and lowering a basic node preserves its encoding.

```rust
use fitsh_compiler::{FitIR, VmIR, ir};

let vm: VmIR = ir::lower(&ir::push_num(42)).unwrap();
let fit: FitIR = vm.lift();
assert_eq!(ir::lower(&fit).unwrap().serialize().unwrap(), vm.serialize().unwrap());
```

- `fitshc` compiles contracts, debug and release builds, relocation data, locking scripts and source maps.
- `lang` handles tokenization, parsing and type checking. Use `lang::format_ir_body(&body, map, "  ")` to print FitIR. The compilation unit supplies inline functions and struct declarations.
- `ir::lower_body` converts FitIR into VmIR. `ir::encode_body` encodes on-chain IR. `ir::emit_with_map` uses hvm-codegen to produce bytecode with source positions.
- [fitsh-view](../view/) shares VmIR decompilation, disassembly and review output with the SDK.
- `ir::rv64` produces RV64IM and RV64IMC code for HVM.
- `rt`, `ir`, `contract` and `action` reuse wire formats from vmwire and contract admission logic from hvm-codegen.

From the fitshc workspace, run `python3 ../fullnodetest/scripts/test-workspace.py fitshc test -p fitsh-compiler` to test compilation, mainnet bindings and HVM execution.
