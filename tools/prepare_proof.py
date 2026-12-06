"""Cache only the Mathlib modules required by the pinned Aeneas Lean backend."""

import argparse
from pathlib import Path
import re
import subprocess

IMPORT = re.compile(
    r"^(?:(?:public|meta|private) )*import (?:all )?"
    r"((?:Mathlib|Batteries)(?:\.[A-Za-z0-9_]+)*)\b",
    re.M,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aeneas_dir", type=Path)
    args = parser.parse_args()
    lean = (args.aeneas_dir / "backends" / "lean").resolve()
    sources = [lean / "Aeneas.lean", lean / "AeneasMeta.lean"]
    for folder in ("Aeneas", "AeneasMeta"):
        sources.extend((lean / folder).rglob("*.lean"))
    modules = {name for source in sources for name in IMPORT.findall(source.read_text())}
    if not modules:
        raise SystemExit("could not find Aeneas's Lean dependencies")
    modules.add("Qq.Typ")
    subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=lean, check=True)


if __name__ == "__main__":
    main()
