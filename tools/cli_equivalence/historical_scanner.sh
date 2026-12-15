#!/usr/bin/env bash
# Executed only inside the retirement verification environment. Keep the
# frozen scanner proof and mutations independent of the current JsCore gate.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/historical_scanner.sh STAGE NEW_DIRECTORY' >&2
    exit 2
fi
stage=$(cd "$1" && pwd)
mkdir "$2"
audit=$(cd "$2" && pwd)
cd "$(dirname "$0")/../.."
oracle="$audit/reference"
bash tools/cli_equivalence/archive_oracle.sh "$oracle" \
    proof/ValidateScannerMain.lean proof/generated/ScannerArtifact.lean tools/test_scanner_validation.py
mkdir -p "$audit/proof/generated" "$audit/dist"
cp "$stage/dist/scanner.mjs" "$audit/dist/scanner.mjs"
driver="$oracle/proof/ValidateScannerMain.lean"
certificate="$audit/proof/generated/ScannerArtifact.lean"
lean -DwarningAsError=true --run "$driver" "$audit/dist/scanner.mjs" "$certificate"
cmp "$oracle/proof/generated/ScannerArtifact.lean" "$certificate"
lean -DwarningAsError=true --root="$audit/proof/generated" "$certificate"
# Use the current shared failure classifier for the historical cases.
PYTHONPATH="$PWD/tools" python3 -B "$oracle/tools/test_scanner_validation.py" "$audit/dist/scanner.mjs" "$driver"
cmp "$stage/dist/scanner.mjs" "$audit/dist/scanner.mjs"
