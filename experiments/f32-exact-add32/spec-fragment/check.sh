#!/bin/sh
# Separate experimental replay; the parent check.sh and all production gates are unchanged.
set -eu
: "${LEAN:?Set LEAN to absolute pinned Lean 4.36.0 binary}"
: "${AENEAS_LEAN_PATH:?Set AENEAS_LEAN_PATH to the pinned Aeneas compiled Lean dependencies}"
case "$#" in
  3) mode=build ;;
  4) test "$1" = --existing-artifacts || exit 2; mode=recheck; shift ;;
  *) echo "usage: $0 CHARON EMITTER PATCHED_AENEAS | --existing-artifacts LLBC EMITTED_JS GENERATED_ADD32_LEAN" >&2; exit 2 ;;
esac
for p in "$LEAN" "$1" "$2" "$3"; do
  case "$p" in /*) ;; *) echo "Expected absolute path: $p" >&2; exit 2 ;; esac
done
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
parent=$(CDPATH= cd -- "$src/.." && pwd)
"$LEAN" --version | grep -F '4.36.0'
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT HUP INT TERM
cp "$parent"/*.lean "$parent"/add32.rs "$parent"/bindings.json "$src"/*.lean "$dir"
cd "$dir"
if [ "$mode" = build ]; then
  RUSTUP_TOOLCHAIN=nightly-2026-11-25 RUST_LOG=warn "$1" rustc \
    --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file="$dir/add32.llbc" -- --crate-type=lib --edition=2024 \
    -C overflow-checks=on add32.rs
  "$2" add32.llbc exact-add32.mjs bindings.json
  "$3" -backend lean "$dir/add32.llbc" -dest "$dir" -namespace F32Add
else
  echo 'RECHECK ONLY: caller supplied artifacts; common-LLBC provenance is not established by this mode.' >&2
  cp "$1" add32.llbc
  cp "$2" exact-add32.mjs
  cp "$3" Add32.lean
fi
python3 "$parent/make_mutations.py"
export LEAN_PATH="$dir:$AENEAS_LEAN_PATH"
for mod in FloatTargetModel Add32Fragment ExactRound MixedRound Gap27 RoundPadding LargeGap \
    NormalNeighbour LargeFiniteAdd Subnormal PackedBoundary Round64Boundary PackedAdd \
    GuardBoundary ExactAdd32Bridge ExactArtifactProof ExactChecked Add32 SourceAdd32; do
    "$LEAN" -DwarningAsError=true --root="$dir" -o "$dir/$mod.olean" "$dir/$mod.lean"
done
"$LEAN" -DwarningAsError=true --root="$dir" "$dir/ExtendedControls.lean"
"$LEAN" -DwarningAsError=true --root="$dir" "$dir/Add32SpecFragment.lean"
