#!/usr/bin/env bash
# Use exactly the Rust fixtures compiled by the independent reference.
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
rustc --print cfg | grep -Fx 'target_pointer_width="64"'
for name in known_none moved_slots moved_vector vec_ctor_owned vector_new owned_text; do
    source="tools/llbc_${name}_fixture.rs"
    cmp "$source" "$work/reference/$source"
    for target in host wasm32; do
        args=()
        if [[ "$target" == wasm32 ]]; then args+=(--target=wasm32-unknown-unknown); fi
        "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
            --dest-file="$out/$name-$target.llbc" -- --crate-type=lib --edition=2024 \
            --out-dir="$out" -C overflow-checks=on "${args[@]}" "$source"
    done
    if [[ "$name" != vector_new ]]; then
        native="tools/llbc_${name}_native.rs"
        cmp "$native" "$work/reference/$native"
        rustc --edition=2024 -C overflow-checks=on "$native" -o "$out/$name"
    fi
done
"$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file="$out/user-drop.llbc" -- --crate-type=lib --edition=2024 \
    --out-dir="$out" -C overflow-checks=on tools/cli_equivalence/owned_outputs/field_drop.rs
rustc --edition=2024 -C overflow-checks=on tools/cli_equivalence/owned_outputs/field_native.rs -o "$out/field_native"
cp "$work/inputs/scalar.mjs" "$out/scalar.mjs"
node tools/cli_equivalence/owned_outputs/check.mjs "$work" "$build" "$out"
