#!/usr/bin/env bash
# Compare independently built reference, Core and packaged outputs.
set -euo pipefail
# Keep the historical serial default. Explicitly bound the CI experiment.
jobs=${VETCH_CLI_BUILD_JOBS:-1}
case "$jobs" in
    1|2) ;;
    *) echo 'VETCH_CLI_BUILD_JOBS must be 1 or 2' >&2; exit 2 ;;
esac
if [[ $# != 5 ]]; then
  echo 'usage: bash run.sh BUNDLE TARGET CLI_ROOT PROFILES NEW_OUTPUT' >&2
  exit 2
fi
bundle=$(cd "$1" && pwd)
target=$(cd "$2" && pwd)
work=$(cd "$3" && pwd)
build=$(cd "$4" && pwd)
mkdir "$5"
out=$(cd "$5" && pwd)
cd "$(dirname "$0")/../../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS="$jobs" CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
here=tools/cli_equivalence/scalar_options
rustc --print cfg | grep -x 'target_pointer_width="64"'
extract() {
    local src=$1 name=$2
    shift 2
    "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$out/$name.llbc" -- --crate-type=lib --edition=2024 \
        --out-dir="$out" -C overflow-checks=on "$@" "$here/$src.rs"
}
extract values host
extract values wasm32 --target=wasm32-unknown-unknown
extract escape escape
mkdir "$out/float"
extract float float/float-host
extract float float/float-wasm32 --target=wasm32-unknown-unknown
rustc --edition=2024 -C overflow-checks=on --cfg native_oracle "$here/float.rs" -o "$out/float/float-native"
rustc --edition=2024 -C overflow-checks=on "$here/native.rs" -o "$out/native"
cp "$work/inputs/scalar.mjs" "$out/scalar.mjs"
cargo build --offline --locked -j "$jobs" --target-dir "$target" --manifest-path emitter/Cargo.toml --bin scalar-unit-check
node "$here/proof_controls.mjs" "$out"
node "$here/check.mjs" "$work" "$build" "$target/debug/scalar-unit-check" "$out"
node "$here/float.mjs" "$work" "$build" "$target/debug/scalar-unit-check" "$out/float"
