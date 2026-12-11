"""Mutation checks for the fail-closed scanner translation validator.

Run inside the Aeneas `lake env`, with the build's compiled Lean modules on
LEAN_PATH. Each mutation must fail without producing a certificate.
"""

from pathlib import Path
import subprocess
import sys
import tempfile

from test_validation import require_rejection


def main():
    source, driver = map(Path, sys.argv[1:])
    text = source.read_text()
    replacements = {
        "loop-bound": ("offset < chunk.length", "offset <= chunk.length"),
        "loop-label": ("$loop0: while", "$loop1: while"),
        "index": ("byte = chunk[offset];", "byte = chunk[phase];"),
        "increment": ("offset += 1;", "offset += 2;"),
        "case-label": ("case 35:", "case 36:"),
        "newline-continue": ("phase = 0;\n        continue $loop0;", "phase = 0;"),
        "fall-through": ("continue $loop0;\n        }\n        break;", "continue $loop0;\n        }"),
        "loose-equality": ("phase === 1", "phase == 1"),
        "unchecked-add": ("($add(headings, 1))", "(headings + 1)"),
        "phase-reset": ("phase = 2;", "phase = 1;"),
        "byte-guard": ("value.length > 0xffffffff", "value.length > 0xfffffffe"),
        "import": ('from "./scalar-add.mjs"', 'from "./scalar.mjs"'),
        "export": ("as scan }", "as scanner }"),
        "return-record": ("headings: headings", "headings: phase"),
        "return-newline": ("return {", "return\n{"),
        "literal-leading-zero": ("case 10:", "case 010:"),
        "missing-semicolon": ("offset = 0;", "offset = 0"),
        "undeclared-local": ("let v0, offset, byte;", "let v0, offset;"),
        "extra-statement": ("phase = 2;", "phase = 2; headings = 0;"),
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
            require_rejection(result, f"scanner validator mutation {name}",
                              "translation validation rejected")
            if output_path.exists():
                raise SystemExit(f"Mutation {name} was not rejected correctly:\n"
                                 f"{result.stdout}\n{result.stderr}")
        # Bypass the IO driver's preflight check: the kernel must independently
        # reject an incorrect claim about the actual module's parsed AST.
        bad_certificate = folder / "Forged.lean"
        bad_certificate.write_text(
            'import ScannerJs\n'
            'set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n'
            'def characters : List Char := ['
            + ', '.join(map(repr, mutations["increment"])) + ']\n'
            'example : JsLoops.parseChars ScannerJs.preamble.toList characters = '
            'some ScannerJs.expected := by rfl\n'
        )
        forged = subprocess.run(["lean", bad_certificate], capture_output=True, text=True,
                                timeout=300)
        require_rejection(forged, "forged scanner certificate")
    print(f"Lean scanner validator rejected {len(mutations)} mutations; "
          "kernel rejected a forged certificate.", flush=True)


if __name__ == "__main__":
    main()
