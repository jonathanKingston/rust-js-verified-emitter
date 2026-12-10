"""Mutation checks for the fail-closed counter translation validator.

Run inside the Aeneas `lake env`, with the build's compiled Lean modules on
LEAN_PATH. Each mutation must fail without producing a certificate.
"""

from pathlib import Path
import json
import subprocess
import sys
import tempfile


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


def main():
    source, driver = map(Path, sys.argv[1:])
    text = source.read_text()
    replacements = {
        "arithmetic": ("$add(v6, 1)", "$sub(v6, 1)"),
        "comparison": ("$lt(v5, 10)", "$gt(v5, 10)"),
        "bound": ("$lt(v5, 10)", "$lt(v5, 11)"),
        "branch": ("if (v4) {", "if (v2) {"),
        "record-write": ("v1.count = v3;", "v1.count = v4;"),
        "record-alias": ("v6 = v3;", "v6 = { count: v4 };"),
        "callee": ("$f27(v6, v7)", "$f20(v6, v7)"),
        "export": ("$f21 as update_mut", "$f20 as update_mut"),
        "guard": ("value > 0xffffffff", "value > 10"),
        "import": ('from "./scalar.mjs"', 'from "./other.mjs"'),
        "return-newline": ("return v0;", "return\nv0;"),
        "identifier-leading-zero": ("v11 = $sub", "v011 = $sub"),
        "literal-leading-zero": ("$lt(v5, 10)", "$lt(v5, 010)"),
        "missing-semicolon": ("v3 = v2;", "v3 = v2"),
        "extra-statement": ("v3 = v2;", "v3 = v2; v1 = 0;"),
    }
    mutations = {}
    for name, (old, new) in replacements.items():
        assert old in text, f"mutation {name} no longer matches the fixture"
        mutations[name] = text.replace(old, new, 1)
    mutations["trailing-code"] = text + "\nglobalThis.compromised = true;\n"
    mutations["duplicate-module"] = text + text
    mutations["truncated-module"] = text.rsplit("export", 1)[0]
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        for name, mutated in mutations.items():
            input_path = folder / f"{name}.mjs"
            output_path = folder / f"{name}.lean"
            input_path.write_text(mutated)
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", driver, input_path, output_path],
                capture_output=True, text=True, timeout=60,
            )
            require_rejection(result, f"validator mutation {name}", "translation validation rejected")
            if output_path.exists():
                raise SystemExit(f"Mutation {name} was not rejected correctly:\n"
                                 f"{result.stdout}\n{result.stderr}")
        # Bypass the IO driver's preflight check: the kernel must independently
        # reject an incorrect claim about the actual module's parsed AST.
        bad_certificate = folder / "Forged.lean"
        bad_certificate.write_text(
            'import CounterValidation\n'
            'set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n'
            'def characters : List Char := [' + ', '.join(map(repr, mutations["bound"])) + ']\n'
            'example : CounterValidation.parseChars characters = '
            'some CounterValidation.expected := by rfl\n'
        )
        forged = subprocess.run(["lean", bad_certificate], capture_output=True, text=True, timeout=180)
        require_rejection(forged, "forged counter certificate")
    print(f"Lean validator rejected {len(mutations)} mutations; kernel rejected a forged certificate.", flush=True)


if __name__ == "__main__":
    main()
