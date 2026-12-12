#!/usr/bin/env bash
# Extract additional production CLI controls from the pinned reference tests.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# != 5 ]]; then
    echo 'usage: bash tools/cli_equivalence/extra.sh BUNDLE REFERENCE_SOURCE INPUTS NEW_EXTRA REFERENCE_BIN' >&2
    exit 2
fi
charon=$(cd "$1" && pwd)/charon
reference=$(cd "$2" && pwd)
inputs=$(cd "$3" && pwd)
mkdir "$4"
dir=$(cd "$4" && pwd)
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1
python3 - "$reference/tools/verify.py" "$dir/record-keyword.rs" <<'PY'
import ast
from pathlib import Path
import sys
# Use exactly the inline source from verify_records. Never reconstruct it
# from a declaration or introduce a new variant of the tested workload.
tree = ast.parse(Path(sys.argv[1]).read_text())
[text] = [ast.literal_eval(call.args[0]) for call in ast.walk(tree)
          if isinstance(call, ast.Call) and ast.unparse(call.func) == 'keyword_source.write_text']
Path(sys.argv[2]).write_text(text)
PY
extract() {
    "$charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$dir/$1.llbc" -- --crate-type=lib --edition=2024 --out-dir="$dir" \
        -C overflow-checks=on "$2"
}
extract record_keyword "$dir/record-keyword.rs"
extract public_roots tools/cli_equivalence/public_roots.rs
# Independent negative Rust extractions. Keep the same two definitions.
sed '/^pub use operations::twice;$/d' tools/cli_equivalence/public_roots.rs > "$dir/roots_hidden.rs"
sed 's/^pub use operations::twice;$/pub use operations::twice as renamed;/' \
    tools/cli_equivalence/public_roots.rs > "$dir/roots_renamed.rs"
extract roots_hidden "$dir/roots_hidden.rs"
extract roots_renamed "$dir/roots_renamed.rs"
for name in unsupported unsupported_match owned_drop result_unwrap; do
    extract "$name" "$reference/tools/$name.rs"
done
cp "$inputs/scalar.mjs" "$dir/scalar.mjs"
printf '%s\n' '{"readable_locals":true}' > "$dir/readable.json"
python3 "$reference/tools/test_readable_order.py" "$5" \
    "$inputs/scanner-host.llbc" "$dir/readable.json" "$dir"
