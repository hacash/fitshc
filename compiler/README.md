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

For function bodies, select `--no-default-features --features syntax`. FitIR lives in memory. Print the high-level FitSH before lowering to VmIR. The HVM backend consumes VmIR directly or reads its binary encoding, IRCode.

```rust
# #[cfg(feature = "syntax")]
# {
use fitsh_compiler::{convert_ir_to_runtime_bytecode, ir, lang};

let chain = chain_policy::ChainPolicy::from_bits(896, chain_policy::Signer::Version(7)).unwrap();
let policy = hvm_address::VmPolicy::bind_versions(chain, 8, 9).unwrap();
let (fit, names) = lang::lang_to_irnode_with_sourcemap("return 42", &policy).unwrap();
let text = lang::format_ir_body(&fit, Some(&names), "  ", &policy);
let rebuilt = lang::lang_to_irnode(&text, &policy).unwrap();
let vm = ir::lower_body(&fit).unwrap();
let bytes = ir::codegen(&vm).unwrap();
let encoded = ir::encode_body(&fit).unwrap();
let (traced, _) = ir::emit_with_map(&fit, &names).unwrap();
assert_eq!(traced, bytes);
assert_eq!(encoded, ir::encode_body(&rebuilt).unwrap());
assert_eq!(bytes, convert_ir_to_runtime_bytecode(&encoded).unwrap());
# }
```

When migrating from `FitOps`, use `ir::lower(&node)?.serialize()?` for a complete tree and `ir::encode_body(&body)?` for a function without its implicit root header. For execution, pass the lowered tree to `ir::codegen`. To collect source positions, use `ir::emit_with_map(&body, &map)?` with the map returned by the same parse. Both function helpers lower internally. Rebuild provenance after changing the tree. The display JSON cannot recover compiler origins.

The instruction table generates one variant per live opcode. Use `node.opcode()` to identify a VM operation and `node.view()` to borrow its payload. The opcode fixes the immediate and child layout. Source-only operations live in `FitExt`. When constructing nodes from user input, use the fallible `try_boxed()` or `try_into_ir()` constructors.

### FitIR operations

Match `FitIR::Ext` directly on one of the seven source operations. Parsing resolves groups and inline exits before returning the tree. Named constants become value expressions. The in-memory source map indexes constant uses, immediate positions, assertions, inline expansions and fields in semantic preorder. The implicit root is zero. Emission maps these occurrences to the lowered tree and final byte intervals.

| Operation | Inputs and behavior |
|---|---|
| `Construct` | Evaluate struct members in resolved declaration order. Build a value or a reference. |
| `Convert` | Attach a type, check a value, erase a type or freeze a reference. Keep checks at the declared site. |
| `FieldRead` | Read a named field path from one base expression. |
| `FieldWrite` | Prepare the writable base before evaluating the replacement. Write back to its owner. |
| `LocalUpdate` | Evaluate the right-hand side before reading and updating the slot. |
| `ItemUpdate` | Evaluate the right-hand side, receiver and key once each, in that order. Read, compute and write back. |
| `FieldUpdate` | Evaluate the right-hand side before preparing the target and reading the field. Preserve the field width. |

Ordinary local and item operations keep their VM forms. In particular, `ITEMSET` yields the container. Field writes and all three updates yield no value. A source operation can expand to several VM instructions without gaining an opcode of its own.

Import `ir::FitAccess` and use `node.inputs()` to walk semantic inputs, including those of extensions. Backend passes that need stack instructions can use `expanded()` where available. Visit only one representation per operation to avoid counting effects twice. The tree remains local to one function and keeps nested expressions intact.

Use `opcode.stack_effect()` for runtime stack requirements and `node.return_value()` for expression positions. A guard can leave a checked value beneath its final assertion. Lowering represents this as an `IRLISTR` (0xf1) operand. Use `IRLIST` (0xfa) for a sequence that leaves no value, such as a compound assignment. Both lists retain intermediate values and code generation checks the result on every normal exit. Branches and their operands remain structured through lowering. Source ranges refer to the emitted instructions.

IR construction and lowering are available with optional features disabled. This example checks that lifting and lowering a basic node preserves its encoding.

```rust
use fitsh_compiler::{FitIR, VmIR, ir};

let vm: VmIR = ir::lower(&ir::push_num(42)).unwrap();
let fit: FitIR = vm.lift();
assert_eq!(ir::lower(&fit).unwrap().serialize().unwrap(), vm.serialize().unwrap());
```

- `fitshc` compiles contracts, debug and release builds, relocation data, locking scripts and source maps.
- `lang` handles tokenization, parsing and type checking. A normalized body can print expanded inline blocks and generated local names. Pass the required declarations for typed structures and calls.
- `ir` lowers FitIR into VmIR. The two bytecode paths above agree for bodies representable in IRCode. The compiler keeps stack-consuming operations in bytecode fragments when the prefix encoding requires an explicit operand.
- [fitsh-view](../view/) shares VmIR decompilation, disassembly and review output with the SDK.
- `ir::rv64` produces RV64IM and RV64IMC code for HVM.
- `rt`, `ir`, `contract` and `action` reuse wire formats from vmwire and contract admission logic from hvm-codegen.

From the fitshc workspace, run `python3 ../fullnodetest/scripts/test-workspace.py fitshc test -p fitsh-compiler` to test compilation, mainnet bindings and HVM execution.
