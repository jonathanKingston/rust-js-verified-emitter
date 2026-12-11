#!/usr/bin/env bash
# Extract the original opt-in workload without changing the production app.
set -euo pipefail

if [[ $# != 3 ]]; then
    echo 'usage: bash tools/stage_original_todo.sh COMPILER_REPO AENEAS_BUNDLE NEW_OUTPUT_DIR' >&2
    exit 2
fi
app=$1
aeneas=$2
out=$3
revision=$(<"$app/tools/fixtures/original-todo-revision")
source_repo=${LLBC_ORIGINAL_TODO_REPO:-$app}
if [[ ! $revision =~ ^[0-9a-f]{40}$ ]] || ! git -C "$source_repo" cat-file -e "$revision^{commit}"; then
    echo "Original TodoMVC commit $revision is missing from $source_repo" >&2
    exit 1
fi

mkdir "$out"
mkdir "$out/source" "$out/dist"
git -C "$source_repo" archive "$revision" -- \
    lean-toolchain rust-toolchain.toml \
    browser-rust src/todo.rs proof/BrowserPlatform.lean proof/BrowserBoundary.lean \
    browser/todo tools/dom_listener_lifetime_checks.mjs |
    tar -xf - -C "$out/source"
printf '%s\n' "$revision" > "$out/source-revision"

(
    cd "$out/source"
    export LEAN_PATH="$out"
    lean -DwarningAsError=true --root=proof -o "$out/BrowserPlatform.olean" proof/BrowserPlatform.lean
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean bindings > "$out/dom-bindings.json"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean js > "$out/dist/dom-checked.mjs"
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean entry > "$out/dist/todo-entry.mjs"
)
(
    cd "$out/source/browser-rust"
    export CARGO_TARGET_DIR="$out/target"
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true
    "$aeneas/charon" cargo --merge-crates --merged-crate-name todomvc \
        --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$out/todo-dom.llbc" -- --locked --workspace
)
