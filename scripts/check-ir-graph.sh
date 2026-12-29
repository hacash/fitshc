#!/usr/bin/env bash
# Check production edges only. Compiler tests deliberately execute on HVM.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

check_graph() {
    local root="$1" required="$2" forbidden="$3" packages dep manifest=Cargo.toml
    shift 3
    # Select the owning workspace to avoid feature unification with FitSH.
    case "$root" in
        vmwire|hvm-codegen|hvm) manifest=../hvm/Cargo.toml ;;
    esac
    packages="$(cargo tree --locked --manifest-path "$manifest" -e normal -p "$root" --format '{p}' --prefix none "$@" |
        awk '{print $1}' | sort -u)"
    for dep in $required; do
        if ! grep -Fxq "$dep" <<<"$packages"; then
            echo "$root is missing $dep" >&2
            return 1
        fi
    done
    if grep -Ex "$forbidden" <<<"$packages" >&2; then
        echo "Unexpected dependency in $root" >&2
        return 1
    fi
    echo "$root dependency graph OK"
}

execution='sys|libsecp256k1|base|hacash-params|mainnet-exec-params|mainnet-tx|hvm|rv64|devchain|engine|chain|node|mainnet|protocol|fitshc'
check_graph vmwire '' "$execution|hvm-codegen|fitsh-view|fitsh-compiler" "$@"
check_graph vmwire '' "$execution|hvm-codegen|fitsh-view|fitsh-compiler" --no-default-features "$@"
check_graph vmwire '' "$execution|hvm-codegen|fitsh-view|fitsh-compiler" --no-default-features --features program "$@"
check_graph vmwire 'base action-derive' 'hvm|hvm-api|hvm-codegen|rv64|protocol|engine|fitshc' --no-default-features --features actions "$@"
check_graph hvm-codegen vmwire "$execution|fitsh-view|fitsh-compiler" "$@"
check_graph fitsh-view vmwire "$execution|hvm-codegen|fitsh-compiler" "$@"
check_graph fitsh-compiler 'vmwire fitsh-view hvm-codegen' "$execution" "$@"
# Parameter-only HVM excludes the wire and runtime crates, as in mainnet-exec-params.
check_graph hvm 'hvm-address' 'vmwire|hvm-exec|hvm-codegen|rv64|fitsh-view|fitsh-compiler|fitshc' --no-default-features "$@"
check_graph hvm 'vmwire hvm-codegen rv64' 'fitsh-view|fitsh-compiler|fitshc' --features hvm/execute "$@"
check_graph devchain 'protocol vmwire' 'fitsh-compiler|fitsh-view|fitshc|fullnode|mainnet|hacash-params|mainnet-tx|mainnet-exec-params' "$@"
check_graph devchain 'hvm engine chain' 'fitsh-compiler|fitsh-view|fitshc|fullnode|mainnet|hacash-params|mainnet-tx|mainnet-exec-params' --features devchain/execute "$@"
compiler='fitsh-compiler|fitsh-view|hvm-codegen'
check_graph fitshc '' "$compiler|hvm|devchain|engine|mainnet-tx|mainnet-exec-params|ureq" --no-default-features "$@"
runtime='hvm|hvm-exec|hvm-test-backend|devchain|engine|mainnet-exec-params|rv64|chain|node'
check_graph fitshc fitsh-compiler "$runtime|ureq|mainnet-tx|hacash-params|sys|libsecp256k1" --no-default-features --features build "$@"
check_graph fitshc mainnet-tx "$runtime|ureq|$compiler" --no-default-features --features deploy "$@"
check_graph fitshc 'mainnet-tx ureq' "$runtime|$compiler" --no-default-features --features online-quote "$@"
check_graph fitshc 'hvm devchain mainnet-exec-params' 'mainnet-tx|ureq' --no-default-features --features simulation "$@"
check_graph fitshc 'mainnet-tx fitsh-compiler' "$runtime|ureq" --no-default-features --features build,deploy "$@"
check_graph fitshc 'mainnet-tx devchain' 'ureq' --no-default-features --features offline-cli "$@"
check_graph fitshc 'mainnet-tx devchain ureq' 'fullnode' "$@"

# A package-level check cannot distinguish wire actions from program verification.
for mode in deploy online-quote; do
    features=$(cargo tree --locked -p fitshc -e normal --no-default-features --features "$mode" \
        --format '{p}|{f}' --prefix none "$@" | awk -F'|' '/^vmwire / {split($2, f, " "); print f[1]}' | sort -u)
    if [[ "$features" != actions ]]; then
        echo "Unexpected vmwire features for $mode: $features" >&2
        exit 1
    fi
done
