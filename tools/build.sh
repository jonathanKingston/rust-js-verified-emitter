#!/usr/bin/env bash
set -euo pipefail

app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
if [[ $# != 1 ]]; then
    echo "usage: $0 /path/to/Aeneas-release-bundle" >&2
    exit 2
fi
aeneas=$(cd -- "$1" && pwd)
toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$app/rust-toolchain.toml")
lean_version=$(cat "$app/lean-toolchain")

if [[ $("$aeneas/charon" toolchain-version) != "$toolchain" ||
      $("$aeneas/charon" version) != *e24d723784bbaf54f33165d3b50ef1fe056de168* ||
      $("$aeneas/aeneas" -version) != "aeneas nightly-2026.12.06-7d2dc39" ||
      $(cat "$aeneas/backends/lean/lean-toolchain") != "$lean_version" ]]; then
    echo "The bundle does not match the pinned Charon/Aeneas/Lean versions." >&2
    exit 1
fi

staged=$(mktemp -d)
trap 'rm -rf -- "$staged"' EXIT
(
    cd "$app"
    lean -DwarningAsError=true --root=proof -o "$staged/ScalarEmitter.olean" proof/ScalarEmitter.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$staged/scalar.mjs"
)
(
    cd "$app"
    export RUSTUP_TOOLCHAIN="$toolchain"
    extraction=(--preset=aeneas --sysroot=default --no-dedup-serialized-ast)
    "$aeneas/charon" cargo "${extraction[@]}" --dest-file="$staged/counter.llbc"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/host.llbc" \
        -- --crate-name=counter_host --crate-type=lib --edition=2024 src/host.rs
    cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter"
    emitter="$app/target/emitter/debug/llbc-emit-js"
    "$emitter" "$staged/counter.llbc" "$staged/counter.mjs" bindings.json
    "$emitter" "$staged/host.llbc" "$staged/host.mjs" bindings.json
)
"$aeneas/aeneas" -backend lean "$staged/counter.llbc" -dest "$staged" -namespace CounterModel
(
    cd "$aeneas/backends/lean"
    lake env bash -c '
        set -euo pipefail
        export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
        lean -DwarningAsError=true --root="$1" -o "$1/Counter.olean" "$1/Counter.lean"
        lean -DwarningAsError=true "$2"
    ' _ "$staged" "$app/proof/Bounded.lean"
)
mkdir -p "$app/dist" "$app/proof/generated"
cp "$staged/Counter.lean" "$app/proof/generated/Counter.lean"
cp "$staged/"{counter.mjs,counter.d.mts,host.mjs,host.d.mts,scalar.mjs} "$app/dist/"
