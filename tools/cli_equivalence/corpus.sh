#!/usr/bin/env bash
# More public three-path requests made by the reference verification scripts.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/corpus.sh BUNDLE RUN' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
reference="$work/reference"
dir="$work/public"
cd "$(dirname "$0")/../.."
export CARGO_BUILD_JOBS=1
mkdir "$dir"
mkdir -p "$dir/target/emitter/debug" "$dir/tools"
# Execute the unmodified generated Rust/native/Core driver in an isolated
# root, including its own legacy emitter, runtime and JavaScript checks.
cp "$work/target-reference/debug/"{llbc-emit-js,scalar-core-check} "$dir/target/emitter/debug/"
cp "$reference/tools/generated_scalars.mjs" "$dir/tools/"
cp "$work/inputs/scalar.mjs" "$dir/"
python3 -B - "$bundle" "$reference" "$dir" <<'PY'
import ast
import json
import os
from pathlib import Path
import sys
bundle, reference, out = map(Path, sys.argv[1:])
sys.path.insert(0, str(reference / 'tools'))
import verify_generated_scalars
verify_generated_scalars.verify(out, bundle, os.environ.copy(), out)
for script, first in [('verify_compilation_unit', 'chain'), ('verify_scalar_core', 'calculate')]:
    tree = ast.parse((reference / 'tools' / (script + '.py')).read_text())
    [names] = [ast.literal_eval(node.value) for node in ast.walk(tree)
               if isinstance(node, ast.Assign) and ast.unparse(node.targets[0]) == 'names']
    assert names[0] == first
    (out / (first + '.json')).write_text(json.dumps({'owned_collections': True, 'export_only': names}))
PY
extract() {
    local target=()
    if [[ ${4:-} == wasm32 ]]; then target=(--target=wasm32-unknown-unknown); fi
    "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$dir/$1.llbc" -- --crate-name="$2" --crate-type=lib --edition=2024 \
        --out-dir="$dir" -C overflow-checks=on "${target[@]}" "$reference/tools/$3.rs"
}
extract calls call_frontend_fixture call_frontend_fixture
extract sequence counter scalar_conformance
extract empty empty_source empty_record_fixture
extract loops loop_source loop_fixture
extract loop-proof loop_proof_source aeneas_loop_fixture
rustc --edition=2024 -C overflow-checks=on "$reference/tools/aeneas_loop_native.rs" -o "$dir/native-loops"
for width in host wasm32; do
    extract "switch-$width" llbc_u8_switch_fixture llbc_u8_switch_fixture "$width"
    extract "bridge-$width" llbc_u8_switch_fixture llbc_u8_switch_bridge "$width"
done
rustc --edition=2024 --target=wasm32-unknown-unknown --crate-type=cdylib -C overflow-checks=on \
    "$reference/tools/llbc_u8_switch_wasm.rs" -o "$dir/control.wasm"
