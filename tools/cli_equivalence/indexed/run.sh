#!/usr/bin/env bash
# Replay the existing native/witness fixture through the actual CLI.
set -euo pipefail
if [[ $# != 4 ]]; then
    echo 'usage: bash run.sh BUNDLE CLI_ROOT PROFILES NEW_OUTPUT' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
mkdir "$4"
out=$(cd "$4" && pwd)
cd "$(dirname "$0")/../../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN
here=tools/cli_equivalence/indexed
source=tools/llbc_indexed_removal_source_fixture.rs
cmp "$source" "$work/reference/$source"
rustc --print cfg | grep -Fx 'target_pointer_width="64"'
rustc --edition=2024 -C overflow-checks=on --test "$source" -o "$out/native"
"$out/native"
for width in host wasm32; do
    args=()
    if [[ "$width" == wasm32 ]]; then args+=(--target=wasm32-unknown-unknown); fi
    "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$out/$width.llbc" -- --crate-type=lib --edition=2024 \
        --out-dir="$out" -C overflow-checks=on "${args[@]}" "$source"
done
cp "$work/inputs/scalar.mjs" "$out/scalar.mjs"
node "$here/proof_controls.mjs" "$out"
node "$here/check.mjs" "$work" "$build" "$out"
