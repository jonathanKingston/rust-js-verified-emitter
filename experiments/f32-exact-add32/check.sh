#!/bin/sh
# Re-emit this isolated source from pinned Charon and the candidate emitter,
# then prove exact checker acceptance and run separate raw runtime controls.
# Pass absolute paths: the build is staged in a fresh temporary directory.
set -eu
if [ "$#" != 2 ]; then
  echo "usage: $0 /absolute/charon /absolute/llbc-emit-js" >&2
  exit 2
fi
charon=$1
emitter=$2
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lean=${LEAN:-lean}
"$lean" --version | grep -F '4.36.0'
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT HUP INT TERM
cp "$source"/*.lean "$source"/add32.rs "$source"/bindings.json "$dir"
cd "$dir"
export LEAN_PATH="$dir"
RUSTUP_TOOLCHAIN=nightly-2026-11-25 RUST_LOG=warn "$charon" rustc \
  --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
  --dest-file="$dir/add32.llbc" -- --crate-type=lib --edition=2024 \
  -C overflow-checks=on add32.rs
"$emitter" add32.llbc exact-add32.mjs bindings.json
# Write textual mutations without loading or executing any generated module.
# Node runs only after exact kernel source acceptance and all Lean checks.
python3 "$source/make_mutations.py"
for mod in FloatTargetModel Add32Fragment ExactRound MixedRound Gap27 RoundPadding LargeGap \
    NormalNeighbour LargeFiniteAdd Subnormal PackedBoundary Round64Boundary PackedAdd \
    GuardBoundary ExactAdd32Bridge ExactArtifactProof; do
    "$lean" -DwarningAsError=true --root="$dir" -o "$dir/$mod.olean" "$dir/$mod.lean"
done
"$lean" -DwarningAsError=true --root="$dir" "$dir/ExactChecked.lean"
"$lean" -DwarningAsError=true --root="$dir" "$dir/ExtendedControls.lean"
python3 "$source/raw_controls.py"
