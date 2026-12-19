#!/usr/bin/env bash
# Run after build.sh. Capture the first diagnostics for pinned source and controls.
set -euo pipefail
cd "$(dirname "$0")"
t="$PWD/../../target/commonmark"
bin="$t/compiler/debug"
cargo build --locked --manifest-path ../../emitter/Cargo.toml --bin scalar-unit-emit --target-dir "$t/compiler"
cargo build --locked --manifest-path "$t/62c16beb92b83f68c9924c5bb05eff1d684e1c0a/experiments/shared-bytecode/Cargo.toml" --target-dir "$t/compiler"
echo '{"owned_collections":true}' >"$t/owned.json"
echo '{"roots":["render"],"exports":[{"name":"render","function":0}],"boundary":"checked_rust_scalars"}' >"$t/manifest.json"
echo 'pub fn render(_: &[u8]) -> String {String::new()}' > "$t/reduce.rs"
echo 'pub fn render(_: &[u8]) -> u32 {0}' > "$t/control.rs"
extract() {
    local name=$1
    shift
    (cd pulldown
     CARGO_TARGET_DIR="$t/full" charon cargo --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$t/$name.llbc" -- --locked --lib "$@")
}
extract pulldown
extract text --features str
probe() {
    echo "$name / $1"
    shift
    if "$@"; then echo accepted; else echo "refused ($?)"; fi
}
for name in pulldown text reduce control engine; do
    if [[ $name = reduce || $name = control ]]; then
        charon rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast --dest-file="$t/$name.llbc" -- \
            --crate-type=lib --edition=2024 "$t/$name.rs"
    fi
    if [[ $name != engine ]]; then
        probe default "$bin/llbc-emit-js" "$t/$name.llbc" "$t/$name-default.mjs" ../../scanner-bindings.json
        probe owned "$bin/llbc-emit-js" "$t/$name.llbc" "$t/$name-owned.mjs" "$t/owned.json"
        probe scalar "$bin/scalar-unit-emit" llbc "$t/$name.llbc" "$t/manifest.json" "$t/$name-shared.mjs"
    fi
    probe stock-vm "$bin/shared-bytecode" "$t/$name.llbc" "$t/$name-vm" render
done
