"""Mutation checks for the fail-closed counter translation validator.

Run inside the Aeneas `lake env`, with the build's compiled Lean modules on
LEAN_PATH. Each mutation must fail without producing a certificate.
"""

from pathlib import Path
import subprocess
import sys
import tempfile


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
            if (result.returncode == 0 or output_path.exists()
                    or "translation validation rejected" not in result.stderr):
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
        if (forged.returncode == 0 or "error:" not in forged.stdout
                or "maximum" in forged.stdout):
            raise SystemExit(f"Kernel did not reject the forged certificate:\n{forged.stdout}\n{forged.stderr}")
    print(f"Lean validator rejected {len(mutations)} mutations; kernel rejected a forged certificate.", flush=True)


if __name__ == "__main__":
    main()
