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
artifacts=(counter-core.mjs counter-core.d.mts counter.mjs counter.d.mts host.mjs host.d.mts scalar.mjs scalar-add.mjs
    scanner.mjs scanner.d.mts todo.mjs todo.d.mts todo-dom.mjs todo-dom.d.mts
    dom-checked.mjs dom-idl.mjs todo-entry.mjs todo-app.mjs)
emitter="$app/target/emitter/debug/llbc-emit-js"
(
    cd "$app"
    RUSTUP_TOOLCHAIN="$toolchain" cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter"
    target/emitter/debug/webidl-dom-bindgen node_modules/@webref/idl "$staged"
    diff -u browser-rust/js-dom/src/webidl.rs "$staged/webidl.rs"
    python3 tools/gen_todo_snapshot.py schemas/todo_snapshot.json "$staged"
    diff -u src/todo_snapshot.rs "$staged/todo_snapshot.rs"
    diff -u proof/TodoSnapshot.lean "$staged/TodoSnapshot.lean"
    lean -DwarningAsError=true --root=proof -o "$staged/CoreScalar.olean" proof/CoreScalar.lean
    LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" \
        lean -DwarningAsError=true --root=proof proof/CoreAddJs.lean
    lean -DwarningAsError=true --root=proof -o "$staged/ScalarEmitter.olean" proof/ScalarEmitter.lean
    export LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}"
    lean -DwarningAsError=true --root=proof -o "$staged/LlbcCheckedAdd.olean" proof/LlbcCheckedAdd.lean
    lean -DwarningAsError=true --root=proof -o "$staged/ScalarBranching.olean" proof/ScalarBranching.lean
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$staged/scalar.mjs"
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean --add-only > "$staged/scalar-add.mjs"
    lean -DwarningAsError=true --run proof/ScalarEmitMain.lean --rust > "$staged/scalar_bindings.rs"
    if ! diff -u emitter/src/scalar_bindings.rs "$staged/scalar_bindings.rs"; then
        echo "Emitter bindings differ from the Lean-checked mapping." >&2
        exit 1
    fi
    python3 tools/test_checked_add_mapping.py proof/LlbcCheckedAdd.lean
    lean -DwarningAsError=true --run proof/LlbcOption.lean > "$staged/option_bindings.rs"
    if ! diff -u emitter/src/option_bindings.rs "$staged/option_bindings.rs"; then
        echo "Emitter Option bindings differ from the Lean-checked mapping." >&2
        exit 1
    fi
    python3 tools/test_option_mapping.py proof/LlbcOption.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserPlatform.olean" proof/BrowserPlatform.lean
    lean -DwarningAsError=true --root=proof -o "$staged/BrowserWire.olean" proof/BrowserWire.lean
    lean -DwarningAsError=true --root=proof -o "$staged/TodoSnapshot.olean" proof/TodoSnapshot.lean
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean bindings > "$staged/dom-bindings.json"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean js > "$staged/dom-checked.mjs"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean entry > "$staged/todo-entry.mjs"
)
(
    cd "$app"
    export RUSTUP_TOOLCHAIN="$toolchain"
    extraction=(--preset=aeneas --sysroot=default --no-dedup-serialized-ast)
    "$aeneas/charon" cargo "${extraction[@]}" --dest-file="$staged/counter.llbc"
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/host.llbc" \
        -- --crate-name=counter_host --crate-type=lib --edition=2024 src/host.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/scanner.llbc" \
        -- --crate-name=scanner --crate-type=lib --edition=2024 -C overflow-checks=on src/scanner.rs
    "$aeneas/charon" rustc "${extraction[@]}" --dest-file="$staged/todo.llbc" \
        -- --crate-name=todo --crate-type=lib --edition=2024 -C overflow-checks=on src/todo.rs
    "$emitter" "$staged/counter.llbc" "$staged/counter.mjs" bindings.json
    "$emitter" "$staged/counter.llbc" "$staged/counter-core.mjs" core-counter-bindings.json
    "$emitter" "$staged/host.llbc" "$staged/host.mjs" bindings.json
    "$emitter" "$staged/scanner.llbc" "$staged/scanner.mjs" scanner-bindings.json
    "$emitter" "$staged/todo.llbc" "$staged/todo.mjs" todo-bindings.json
    (
        cd browser-rust
        export CARGO_TARGET_DIR="$app/target/browser-rust"
        export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true
        "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc "${extraction[@]}" \
            --dest-file="$staged/todo-dom.llbc" -- --locked --workspace
    )
    "$emitter" "$staged/todo-dom.llbc" "$staged/todo-dom.mjs" "$staged/dom-bindings.json"
    python3 tools/test_dom_signature.py "$emitter" "$staged/todo-dom.llbc" \
        "$staged/dom-bindings.json" "$staged/dom-idl-signatures.json"
    (
        cd "$staged"
        "$app/node_modules/.bin/esbuild" todo-entry.mjs \
            --bundle --format=esm --target=es2024 --log-level=error \
            --banner:js='// Generated from Rust LLBC and Lean browser bindings.' \
            --outfile=todo-app.mjs
    )
)
"$aeneas/aeneas" -backend lean "$staged/counter.llbc" -dest "$staged" -namespace CounterModel
"$aeneas/aeneas" -backend lean "$staged/scanner.llbc" -dest "$staged" -namespace MarkdownModel
mkdir -p "$staged/proof/generated" "$staged/dist"
for artifact in "${artifacts[@]}"; do
    mv "$staged/$artifact" "$staged/dist/"
done
(
    cd "$aeneas/backends/lean"
    lake env bash -c '
        set -euo pipefail
        export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
        lean -DwarningAsError=true --root="$1" -o "$1/Counter.olean" "$1/Counter.lean"
        lean -DwarningAsError=true --root="$1" -o "$1/Scanner.olean" "$1/Scanner.lean"
        lean -DwarningAsError=true --root="$2/proof" "$2/proof/ScannerBounds.lean"
        lean -DwarningAsError=true --root="$2/proof" -o "$1/Bounded.olean" "$2/proof/Bounded.lean"
        lean -DwarningAsError=true --root="$2/proof" -o "$1/CounterValidation.olean" "$2/proof/CounterValidation.lean"
        lean -DwarningAsError=true --run "$2/proof/ValidateCounterMain.lean" \
            "$1/dist/counter.mjs" "$1/proof/generated/CounterArtifact.lean"
        lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/CounterArtifact.lean"
        python3 "$2/tools/test_validation.py" "$1/dist/counter.mjs" "$2/proof/ValidateCounterMain.lean"
        lean -DwarningAsError=true --root="$2/proof" -o "$1/CoreCounterValidation.olean" "$2/proof/CoreCounterValidation.lean"
        lean -DwarningAsError=true --run "$2/proof/ValidateCoreCounterMain.lean" \
            "$1/dist/counter-core.mjs" "$1/proof/generated/CoreCounterArtifact.lean"
        lean -DwarningAsError=true --root="$1/proof/generated" "$1/proof/generated/CoreCounterArtifact.lean"
        python3 "$2/tools/test_core_counter_validation.py" "$1/dist/counter-core.mjs" "$2/proof/ValidateCoreCounterMain.lean"
    ' _ "$staged" "$app"
)
mkdir -p "$app/dist" "$app/proof/generated"
cp "$staged/Counter.lean" "$app/proof/generated/Counter.lean"
cp "$staged/proof/generated/CounterArtifact.lean" "$app/proof/generated/CounterArtifact.lean"
cp "$staged/proof/generated/CoreCounterArtifact.lean" "$app/proof/generated/CoreCounterArtifact.lean"
for artifact in "${artifacts[@]}"; do
    cp "$staged/dist/$artifact" "$app/dist/"
done
