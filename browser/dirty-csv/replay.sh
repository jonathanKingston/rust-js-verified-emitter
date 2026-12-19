#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=browser/dirty-csv
out="$PWD/$d/work"
pin=62c16beb92b83f68c9924c5bb05eff1d684e1c0a
vm="$out/pin/experiments/shared-bytecode"
mkdir -p "$out/pin" "$d/assets"
[[ $(charon version) == *e24d723784bbaf54f33165d3b50ef1fe056de168* ]]
[[ $(wasm-opt --version) == *version_134.a* ]]
if ! git cat-file -e "$pin^{commit}" 2>/dev/null; then
  git fetch --no-tags origin "$pin"
fi
git archive "$pin" experiments/shared-bytecode crates emitter counter-host-bindings.json Cargo.toml Cargo.lock |
  tar -x -C "$out/pin"
unset CARGO_TARGET_DIR
cargo build --locked --manifest-path "$vm/Cargo.toml"
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js
charon rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast --dest-file="$out/csv.llbc" -- --crate-type=lib --edition=2024 -C overflow-checks=on "$d/csv.rs"
emitter/target/debug/llbc-emit-js "$out/csv.llbc" "$out/emitted.mjs" scanner-bindings.json
"$vm/target/debug/shared-bytecode" "$out/csv.llbc" "$out/program" scan
rustc --edition=2024 -O -C overflow-checks=on "$d/native.rs" -o "$out/native"
wasm() {
  rustc --edition=2024 --target wasm32-unknown-unknown --crate-type cdylib \
    -C opt-level=z -C panic=abort -C strip=symbols -C lto -C link-arg=-zstack-size=16384 \
    -C overflow-checks="$3" "$1" -o "$out/$2.wasm"
  wasm-opt -Oz --all-features "$out/$2.wasm" -o "$out/$2.opt.wasm"
  wasm-opt -Oz --all-features --converge --minify-imports-and-exports \
    "$out/$2.opt.wasm" -o "$d/assets/$2.wasm"
}
wasm "$d/wasm.rs" direct on
wasm "$vm/runtime/wasm.rs" vm off
cd "$d"
node build.mjs
node test.mjs
node browser.mjs "${1:-}"
