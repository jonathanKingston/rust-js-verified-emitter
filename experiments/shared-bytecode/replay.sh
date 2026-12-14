#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/shared-bytecode.XXXXXXXX")
echo "Artifacts in $out"
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-"$out/target"}
if [[ $(charon version) != *e24d723784bbaf54f33165d3b50ef1fe056de168* ]]; then
  echo "Use the Charon revision in the experiment README" >&2
  exit 1
fi
cargo test --locked
cargo build --locked
charon rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
  --dest-file="$out/library.llbc" -- --crate-type=lib --edition=2024 \
  -C overflow-checks=on fixtures/library.rs
rustc --edition 2024 -O -C overflow-checks=on fixtures/native.rs -o "$out/native"
rustc --edition 2024 --target wasm32-unknown-unknown --crate-type cdylib \
  -C opt-level=z -C panic=abort -C strip=symbols -C lto -C link-arg=-zstack-size=16384 \
  runtime/wasm.rs -o "$out/vm.raw.wasm"
wasm-opt -Oz --all-features "$out/vm.raw.wasm" -o "$out/vm.wasm"
wasm-opt -Oz --all-features --converge --minify-imports-and-exports "$out/vm.wasm" -o "$out/w.wasm"
node --disallow-code-generation-from-strings build.mjs "$out" "$CARGO_TARGET_DIR/debug/shared-bytecode"
node --disallow-code-generation-from-strings check.mjs "$out"
if [[ ${1:-} == --browser ]]; then
  node --disallow-code-generation-from-strings browser/run.mjs "$out"
fi
