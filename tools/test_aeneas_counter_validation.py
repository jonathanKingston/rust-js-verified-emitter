"""Mutation tests for the Aeneas counter module and its JsCore certificate.

Each mutated module must be refused: either the untrusted driver cannot parse
it, or Lean's kernel refutes the certificate's claim that the general checker
accepts it. Each certificate is checked against its own mutated bytes, so the
exact-bytes theorem holds and only the checker can reject it.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection

source, driver = map(Path, sys.argv[1:])
text = source.read_text()
changes = {
    "add-to-sub": ("$s4_checkedAddU32($s29_argument, $s31_value)", "$s8_checkedSubU32($s29_argument, $s31_value)"),
    "comparison": ("$s34_argument < $s36_value", "$s34_argument > $s36_value"),
    "bound": ("$s36_value = 10", "$s36_value = 11"),
    "branch": ("if ($s40_argument)", "if ($s39_argument)"),
    "transfer": ("$s33_block($s39_argument, $s40_argument)", "$s33_block($s40_argument, $s39_argument)"),
    "helper-bound": ("$s7_sum > 0xffffffff", "$s7_sum > 10"),
    "helper-error": ('Error("Rust panic")', 'Error("wrong")'),
    "guard-definition": ("$s1_value > 0xffffffff", "$s1_value > 10"),
    "guard-call": ("$s0_checkU32($s42_argument);", "$s2_checkBool($s42_argument);"),
    "guard-missing": ("$s2_checkBool($s46_argument);\n", ""),
    "return-newline": ("return $s13_argument;", "return\n$s13_argument;"),
    "legacy-name-alias": ("return $s13_argument;", "return v13;"),
    "function-name-alias": ("return $s12_block(", "return $f12("),
    "old-helper-alias": ("$s4_checkedAddU32($s29_argument", "$add($s29_argument"),
    "extra-statement": ("const $s36_value = 10;", "const $s36_value = 10; globalThis.bad = 1;"),
    "unused-binding": ("const $s36_value = 10;", "const $s36_value = 10; const $s99_value = $s35_argument < 1;"),
}
# Exporting `update_mut` from the `update` entry is not a mutation here: both
# exports implement the same Aeneas tree, so the checker rightly accepts it.
mutations = {}
for name, (old, new) in changes.items():
    assert old in text, name
    mutations[name] = text.replace(old, new, 1)
mutations["trailing"] = text + "globalThis.bad = 1;\n"
mutations["duplicate"] = text + text

PARSE_REJECTION = "translation validation rejected"
KERNEL_REJECTION = "Tactic `decide` proved that the proposition"


def check(folder, name, changed):
    root = folder / name
    (root / "dist").mkdir(parents=True)
    (root / "proof" / "generated").mkdir(parents=True)
    module = root / "dist" / "counter-aeneas.mjs"
    certificate = root / "proof" / "generated" / "AeneasCounterArtifact.lean"
    module.write_text(changed)
    result = subprocess.run(["lean", "-DwarningAsError=true", "--run", driver, module, certificate],
                            capture_output=True, text=True, timeout=90)
    if result.returncode != 0:
        require_rejection(result, f"Aeneas module mutation {name}", diagnostic=PARSE_REJECTION)
        if certificate.exists():
            raise AssertionError(f"{name}: rejected module produced a certificate")
        return "parser"
    result = subprocess.run(["lean", "-DwarningAsError=true", f"--root={certificate.parent}", certificate],
                            capture_output=True, text=True, timeout=600)
    require_rejection(result, f"Aeneas module mutation {name} certificate")
    if KERNEL_REJECTION not in result.stdout + result.stderr:
        raise AssertionError(f"{name}: certificate failed for a reason other than the checker\n{result.stdout}")
    return "kernel"


with tempfile.TemporaryDirectory() as folder:
    folder = Path(folder)
    with ThreadPoolExecutor(max_workers=3) as pool:
        outcomes = dict(zip(mutations, pool.map(lambda item: check(folder, *item), mutations.items())))
parsed = sum(1 for how in outcomes.values() if how == "parser")
print(f"Aeneas counter: {len(mutations)} mutations rejected ({parsed} by the parser, "
      f"{len(mutations) - parsed} by the kernel-checked general checker).", flush=True)
