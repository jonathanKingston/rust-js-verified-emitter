"""Mutation tests for the actual Core/Oxc counter artifact and certificate."""
from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection

source, driver = map(Path, sys.argv[1:])
text = source.read_text()
changes = {
    "add-to-sub": ("$s0_checkedAddU32($s14_value, $s15_value)", "$s4_checkedSubU32($s14_value, $s15_value)"),
    "comparison": ("$s29_value < $s30_value", "$s29_value > $s30_value"),
    "bound": ("$s30_value = 10", "$s30_value = 11"),
    "branch": ("if ($s59_value)", "if ($s58_argument)"),
    "transfer": ("$s25_block($s57_argument, $s58_argument", "$s25_block($s58_argument, $s57_argument"),
    "helper-bound": ("$s3_sum > 0xffffffff", "$s3_sum > 10"),
    "helper-error": ('Error("Rust panic")', 'Error("wrong")'),
    "record-write": ("v1.count = v3;", "v1.count = v4;"),
    "export": ("$f21 as update_mut", "$f20 as update_mut"),
    "guard": ("value > 0xffffffff", "value > 10"),
    "return-newline": ("return $s17_value;", "return\n$s17_value;"),
    "legacy-name-alias": ("const $s14_value = $s9_argument", "const $s14_value = v1009"),
    "function-name-alias": ("return $s8_block(", "return $f1008("),
    "old-helper-alias": ("$s0_checkedAddU32($s14_value", "$add($s14_value"),
    "extra-statement": ("const $s14_value = $s9_argument;", "const $s14_value = $s9_argument; globalThis.bad = 1;"),
}
mutations = {}
for name, (old, new) in changes.items():
    assert old in text, name
    mutations[name] = text.replace(old, new, 1)
mutations["trailing"] = text + "globalThis.bad = 1;\n"
mutations["duplicate"] = text + text
with tempfile.TemporaryDirectory() as folder:
    folder = Path(folder)
    for name, changed in mutations.items():
        inp, out = folder / f"{name}.mjs", folder / f"{name}.lean"
        inp.write_text(changed)
        result = subprocess.run(["lean", "-DwarningAsError=true", "--run", driver, inp, out], capture_output=True, text=True, timeout=90)
        require_rejection(result, f"Core validator mutation {name}", "translation validation rejected")
        if out.exists():
            raise AssertionError(f"{name}: {result.stdout}\n{result.stderr}")
    forged = folder / "Forged.lean"
    # Check the bypass attempt in the kernel too, without trusting driver rejection.
    chars = ", ".join(repr(c) for c in mutations["helper-bound"])
    forged.write_text('import CoreCounterValidation\nset_option maxRecDepth 65536\nset_option maxHeartbeats 16000000\n'
                      f'def chars : List Char := [{chars}]\n'
                      'example : CoreCounterValidation.parseChars chars = some CoreCounterValidation.expected := by rfl\n')
    result = subprocess.run(["lean", forged], capture_output=True, text=True, timeout=240)
    require_rejection(result, "forged Core counter certificate")
print(f"Core counter validator rejected {len(mutations)} mutations; kernel rejected forged certificate.", flush=True)
