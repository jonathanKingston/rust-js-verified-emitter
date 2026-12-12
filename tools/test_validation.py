"""Shared helper for the mutation tests: `require_rejection` checks that a
Lean or driver run failed for the intended reason. The counter builds' own
mutation tests are in `test_counter_validation.py`.
"""

from pathlib import Path
import json
import subprocess


def require_rejection(result, label, diagnostic=None, *, mode=None, reason=None):
    """Require normal exit1 and intended failure via the shared Node guard.

    Explicit diagnostics retain the original stderr-only compiler/driver check.
    The default requires a Lean checking error. PR28 additionally selects either
    a kernel false-claim check or a narrow, recorded exporter-admission reason.
    Neither changes the ordinary fatal/uncaught-exception policy.
    Startup/timeouts from the
    original subprocess raise normally; signals/nonchecking exits fail here.
    """
    request = {
        "result": {"status": result.returncode,
                   "signal": f"signal {-result.returncode}" if result.returncode < 0 else None,
                   "stdout": result.stdout, "stderr": result.stderr},
        "label": label, "diagnostic": diagnostic, "mode": mode, "reason": reason,
    }
    checked = subprocess.run(
        ["node", Path(__file__).resolve().with_name("lean_rejection_cli.mjs")],
        input=json.dumps(request), capture_output=True, text=True,
    )
    if checked.returncode != 0:
        raise AssertionError(f"{label}: not a semantic rejection\noriginal exit={result.returncode}\noriginal stdout:\n{result.stdout}\noriginal stderr:\n{result.stderr}\nbridge stdout:\n{checked.stdout}\nbridge stderr:\n{checked.stderr}")
    return json.loads(checked.stdout)
