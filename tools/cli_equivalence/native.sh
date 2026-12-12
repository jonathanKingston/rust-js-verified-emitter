#!/usr/bin/env bash
# Native controls and exact negative fixtures used by the reference verify.py.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/native.sh BUNDLE RUN' >&2
    exit 2
fi
charon=$(cd "$1" && pwd)/charon
work=$(cd "$2" && pwd)
tools="$work/reference/tools"
dir="$work/fixtures"
mkdir "$dir"
python3 -B - "$tools" "$dir" <<'PY'
from pathlib import Path
import ast
import sys
tools, out = map(Path, sys.argv[1:])
tree = ast.parse((tools / 'verify.py').read_text())
for name, negative in [('numeric_enum', 'narrow_enum'), ('try_from_enum', 'try_from_error')]:
    [fn] = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == 'verify_' + name]
    calls = [c for c in ast.walk(fn) if isinstance(c, ast.Call)]
    [inline] = [c.args[0].elts[3] for c in calls if ast.unparse(c.func) == 'run'
                and isinstance(c.args[0], ast.List) and isinstance(c.args[0].elts[0], ast.Constant)
                and c.args[0].elts[0].value == 'node']
    (out / (name + '.js')).write_text(ast.literal_eval(inline))
    [mutation] = [c.args[0] for c in calls if ast.unparse(c.func) == 'unsupported.write_text']
    edits = []
    while ast.unparse(mutation) != 'source.read_text()':
        assert isinstance(mutation, ast.Call) and mutation.func.attr == 'replace'
        edits.append([ast.literal_eval(arg) for arg in mutation.args])
        mutation = mutation.func.value
    text = (tools / (name + '.rs')).read_text()
    for old, new in reversed(edits):
        assert old in text
        text = text.replace(old, new)
    (out / (negative + '.rs')).write_text(text)
PY
for name in generic_export const_generic dyn_trait narrow_enum try_from_error; do
    source="$tools/$name.rs"
    if [[ -f "$dir/$name.rs" ]]; then source="$dir/$name.rs"; fi
    "$charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$dir/$name.llbc" -- --crate-type=lib --edition=2024 --out-dir="$dir" \
        -C overflow-checks=on "$source"
done
for name in signed_float bit_ops wrapping_checked payload_enum result_try generics branching; do
    rustc --edition=2024 -C overflow-checks=on "$tools/${name}_native.rs" -o "$dir/$name"
done
for name in numeric_enum try_from_enum; do
    rustc --edition=2024 -C overflow-checks=on --test "$tools/$name.rs" -o "$dir/$name"
    "$dir/$name" --test-threads=1
done
