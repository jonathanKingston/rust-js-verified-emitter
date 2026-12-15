"""Compile Lean proof files and the proof/ modules they import, in import order.

Usage: python3 tools/proof_areas/compile_lean.py OUT FILE...
Writes each module's .olean to OUT (put OUT on LEAN_PATH), so a proof area can
check its files without tools/build.sh. Imports outside proof/ (Std, Lean) come
from the Lean toolchain; a proof needing Aeneas or Mathlib cannot be in an area.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROOF = ROOT / "proof"


def imports(module):
    text = (PROOF / f"{module}.lean").read_text(encoding="utf-8")
    return [name for name in re.findall(r"^import\s+(\S+)", text, re.M)
            if (PROOF / f"{name}.lean").is_file()]


def order(modules):
    """Modules and their proof/ imports, every import before its importer."""
    done, result = set(), []

    def visit(module, path):
        if module in path:
            raise SystemExit(f"import cycle: {' -> '.join([*path, module])}")
        if module in done:
            return
        for name in imports(module):
            visit(name, [*path, module])
        done.add(module)
        result.append(module)

    for module in modules:
        visit(module, [])
    return result


def main(argv):
    out, files = Path(argv[0]).resolve(), argv[1:]
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [str(out), os.environ.get("LEAN_PATH")])))
    for module in order([Path(file).stem for file in files]):
        print(f"[lean] {module}", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--root=proof", "-o", out / f"{module}.olean",
                        PROOF / f"{module}.lean"], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main(sys.argv[1:])
