#!/usr/bin/env bash
# Build an independent reference from the exact reviewed tree, including in
# a shallow CI checkout. Never read the candidate's compiler as the oracle.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/reference.sh BUNDLE AUDIT_ROOT' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
cd "$(dirname "$0")/../.."
revision=3769bd9cf01e5d05ab036a0cef144ded7c1ea92b
tree=6f282140f402bd888eead287bcb3ac435e43e85f
source_repo=$PWD
if ! git cat-file -e "$revision^{commit}" 2>/dev/null; then
    source_repo="$PWD/target/production-oracle"
fi
[[ $(git -C "$source_repo" rev-parse "$revision^{tree}") == "$tree" ]]
mkdir "$work/reference"
git -C "$source_repo" archive "$revision" | tar -xf - -C "$work/reference"
cargo build --locked --offline -j 1 --manifest-path "$work/reference/emitter/Cargo.toml" \
    --target-dir "$work/target-reference" --bin llbc-emit-js --bin scalar-core-check
reference="$work/target-reference/debug/llbc-emit-js"
bash tools/cli_equivalence/extra.sh "$bundle" "$work/reference" "$work/inputs" "$work/extra" "$reference"
bash tools/cli_equivalence/corpus.sh "$bundle" "$work"
bash tools/cli_equivalence/native.sh "$bundle" "$work"
