#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 5 ]]; then
    echo 'usage: bash aggregate.sh CASE BUNDLE CLI_ROOT PROFILES NEW_OUTPUT' >&2
    exit 2
fi
case "$1" in
    record_options|record_vectors|nested_vectors|module_link) here="tools/cli_equivalence/$1" ;;
    *) echo "unknown aggregate test" >&2; exit 2 ;;
esac
shift
bundle=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
mkdir "$4"
out=$(cd "$4" && pwd)
cd "$(dirname "$0")/../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN
rustc --print cfg | grep -x 'target_pointer_width="64"'
extract() {
    local name=$1
    shift
    "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$out/$name.llbc" -- --crate-type=lib --edition=2024 \
        --out-dir="$out" -C overflow-checks=on "$@" "$here/values.rs"
}
extract host
extract wasm32 --target=wasm32-unknown-unknown
rustc --edition=2024 -C overflow-checks=on --cfg native_oracle "$here/values.rs" -o "$out/native"
cp "$work/inputs/scalar.mjs" "$out/scalar.mjs"
node "$here/proof_controls.mjs" "$out"
node "$here/check.mjs" "$work" "$build" "$out"
