"""Check that Lean rejects an addition route changed to the subtraction helper."""

from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection


def main():
    text = Path(sys.argv[1]).read_text()
    checked = "def checkedU32Add : Helper := .add"
    if text.count(checked) != 1:
        raise SystemExit("Could not locate the checked addition mapping to mutate.")
    with tempfile.TemporaryDirectory() as folder:
        mutated = Path(folder) / "LlbcCheckedAdd.lean"
        mutated.write_text(text.replace(checked, "def checkedU32Add : Helper := .sub"))
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", mutated],
            capture_output=True, text=True, timeout=60,
        )
    diagnostic = require_rejection(result, "checked-add mapping")
    if "error: Type mismatch" not in diagnostic or "some (sourceAdd" not in diagnostic:
        raise SystemExit(f"Lean did not reject the addition-to-subtraction mapping as expected:\n"
                         f"{result.stdout}\n{result.stderr}")
    print("Lean rejected routing LLBC checked u32 addition to subtraction.", flush=True)


if __name__ == "__main__":
    main()
