#!/usr/bin/env bash
# Build an independent reference from the exact reviewed tree, including in
# a shallow CI checkout. Never read the candidate's compiler as the oracle.
set -euo pipefail
# Keep the historical serial default. Explicitly bound the CI experiment.
jobs=${VETCH_CLI_BUILD_JOBS:-1}
case "$jobs" in
    1|2) ;;
    *) echo 'VETCH_CLI_BUILD_JOBS must be 1 or 2' >&2; exit 2 ;;
esac
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/reference.sh BUNDLE AUDIT_ROOT' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
work=$(cd "$2" && pwd)
cd "$(dirname "$0")/../.."
bash tools/cli_equivalence/archive_oracle.sh "$work/reference"
cargo build --locked --offline -j "$jobs" --manifest-path "$work/reference/emitter/Cargo.toml" \
    --target-dir "$work/target-reference" --bin llbc-emit-js --bin scalar-core-check
reference="$work/target-reference/debug/llbc-emit-js"
bash tools/cli_equivalence/extra.sh "$bundle" "$work/reference" "$work/inputs" "$work/extra" "$reference"
bash tools/cli_equivalence/corpus.sh "$bundle" "$work"
bash tools/cli_equivalence/native.sh "$bundle" "$work"
