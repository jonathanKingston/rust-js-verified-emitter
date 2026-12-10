set -euo pipefail
source "$RUNNER_TEMP/compiler-toolchains/env.sh"
# Normal pinned preparation, all raw command output remains on this runner.
npm ci --include=dev > "$RUNNER_TEMP/scanner-diag6144-npm.raw" 2>&1
python3 tools/prepare_proof.py "$AENEAS_DIR" > "$RUNNER_TEMP/scanner-diag6144-prepare.raw" 2>&1
set +e
(
  cd "$AENEAS_DIR/backends/lean"
  lake env node "$GITHUB_WORKSPACE/tools/aeneas-scanner-linux-diagnostic-safe.mjs" \
    "$GITHUB_WORKSPACE" "$AENEAS_DIR" "$RUNNER_TEMP/scanner-diag6144"
) > "$RUNNER_TEMP/scanner-diag6144-console.raw" 2>&1
result=$?
set -e
# This decoder does not print or interpolate arbitrary diagnostic text.
python3 - "$RUNNER_TEMP/scanner-diag6144/safe-summary.json" <<'PY'
import json,sys
allowed_categories={'completed','memory-limit','stack','allocator','internal-panic','unknown-signal','spawn-failure','checking-failure','completion-failure','preflight-failure','insufficient-headroom'}
allowed_phases={'model','extraction','source-compile','export','whole-positive','preflight'}
allowed_signals={None,'SIGABRT','SIGSEGV','SIGKILL','SIGTERM','SIGINT','SIGBUS','SIGILL','other-signal'}
try:
 r=json.load(open(sys.argv[1]));assert set(r)=={'category','phase','exit','signal','maxRssMiB','maxSwapMiB','memoryLimitMiB','hostTotalMiB','hostAvailableMiB','cgroupLimitMiB','cgroupCurrentMiB','effectiveAvailableMiB'}
 assert r['category'] in allowed_categories and r['phase'] in allowed_phases and r['signal'] in allowed_signals
 assert r['exit'] is None or type(r['exit']) is int and 0<=r['exit']<=255
 assert r['memoryLimitMiB'] in {None,4096,5120,6144}
 for key in ['maxRssMiB','maxSwapMiB','hostTotalMiB','hostAvailableMiB','cgroupLimitMiB','cgroupCurrentMiB','effectiveAvailableMiB']:
  assert r[key] is None or type(r[key]) is int and 0<=r[key]<=1048576 and r[key]%64==0
 print(json.dumps(r))
except Exception:
 print('{"category":"preflight-failure","phase":"preflight","exit":null,"signal":null,"maxRssMiB":0,"maxSwapMiB":0}')
 sys.exit(1)
PY
exit "$result"
