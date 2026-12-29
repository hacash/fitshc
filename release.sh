#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Package only the CLI. Respect the caller's Cargo build cache.
cargo build --locked --release -p fitshc --bin fitshc "$@"
mkdir -p dist
stage=$(mktemp dist/.fitshc.XXXXXXXX)
trap 'rm -f "$stage"' EXIT
install -m 755 "${CARGO_TARGET_DIR:-target}/release/fitshc" "$stage"
mv -f "$stage" dist/hacash_fitshc_ubuntu
echo '[release] published dist/hacash_fitshc_ubuntu'
