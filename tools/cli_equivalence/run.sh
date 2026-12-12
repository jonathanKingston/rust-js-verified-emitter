#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'usage: bash tools/cli_equivalence/run.sh BUNDLE ISOLATED_TARGET NEW_RUN' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
mkdir -p "$2"
target=$(cd "$2" && pwd)
mkdir "$3"
work=$(cd "$3" && pwd)
cd "$(dirname "$0")/../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=1
revision=3769bd9cf01e5d05ab036a0cef144ded7c1ea92b
mkdir "$work/reference"
git archive "$revision" | tar -xf - -C "$work/reference"
cargo build --locked --offline -j 1 --manifest-path "$work/reference/emitter/Cargo.toml" \
    --target-dir "$work/target-reference" --bin llbc-emit-js --bin scalar-core-check
reference="$work/target-reference/debug/llbc-emit-js"
bash tools/cli_equivalence/build.sh "$target" "$work/build" --audit
bash tools/cli_parity/prepare.sh "$bundle" "$work/inputs"
bash tools/cli_equivalence/extra.sh "$bundle" "$work/reference" "$work/inputs" "$work/extra" "$reference"
bash tools/cli_equivalence/corpus.sh "$bundle" "$work"
bash tools/cli_equivalence/native.sh "$bundle" "$work"
node --test tools/cli_parity/checks.test.mjs
node tools/cli_parity/verify.mjs "$work/inputs" "$work/build/strict" "$work/strict-audit"
node tools/cli_equivalence/check.mjs "$work" "$work/build" "$work/build/package" "$work/audit"
node tools/cli_equivalence/stage.mjs "$work/audit" "$work/site"
echo "Production comparison: $work/audit/report.json"
