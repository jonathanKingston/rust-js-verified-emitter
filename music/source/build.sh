#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${CHARON:?Set CHARON to the absolute path of the pinned Charon executable}"
: "${VETCH_EMITTER:?Set VETCH_EMITTER to the absolute path of the pinned llbc-emit-js executable}"
[[ $("$CHARON" version) == *e24d723784bbaf54f33165d3b50ef1fe056de168* ]]
[[ $("$CHARON" toolchain-version) == nightly-2026-11-25 ]]
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
if ! RUST_LOG=error "$CHARON" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file="$out/tab_audio.llbc" -- --crate-name tab_audio --crate-type=lib \
    --edition=2024 --out-dir="$out" tab_audio.rs >"$out/charon.log" 2>&1; then
    tail -80 "$out/charon.log" >&2
    exit 1
fi
"$VETCH_EMITTER" "$out/tab_audio.llbc" "$out/tab-audio-core.mjs" bindings.json
if [[ ${1:-} == --check ]]; then
    cmp "$out/tab-audio-core.mjs" ../tab-audio-core.mjs
else
    cp "$out/tab-audio-core.mjs" ../tab-audio-core.mjs
fi
