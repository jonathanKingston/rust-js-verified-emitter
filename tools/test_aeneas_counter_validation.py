"""Mutation tests for the actual Core/Oxc counter artifact and certificate."""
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
    "export": ("$s44_entry as update_mut", "$s41_entry as update_mut"),
    "guard-definition": ("$s1_value > 0xffffffff", "$s1_value > 10"),
    "guard-call": ("$s0_checkU32($s42_argument);", "$s2_checkBool($s42_argument);"),
    "return-newline": ("return $s13_argument;", "return\n$s13_argument;"),
    "legacy-name-alias": ("return $s13_argument;", "return v13;"),
    "function-name-alias": ("return $s12_block(", "return $f12("),
    "old-helper-alias": ("$s4_checkedAddU32($s29_argument", "$add($s29_argument"),
    "extra-statement": ("const $s36_value = 10;", "const $s36_value = 10; globalThis.bad = 1;"),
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
        if out.exists():
            raise AssertionError(f"{name}: certificate output already exists")
        result = subprocess.run(["lean", "-DwarningAsError=true", "--run", driver, inp, out], capture_output=True, text=True, timeout=90)
        require_rejection(result, f"Aeneas module mutation {name}",
                          diagnostic="translation validation rejected")
        if out.exists():
            raise AssertionError(f"{name}: rejected module produced a certificate")
    forged = folder / "Forged.lean"
    # Check the bypass attempt in the kernel too, without trusting driver rejection.
    chars = ", ".join(repr(c) for c in mutations["helper-bound"])
    forged.write_text('import AeneasCounterValidation\nset_option maxRecDepth 65536\nset_option maxHeartbeats 16000000\n'
                      f'def chars : List Char := [{chars}]\n'
                      'example : AeneasCounterValidation.parseChars chars = some AeneasCounterValidation.expected := by rfl\n')
    result = subprocess.run(["lean", forged], capture_output=True, text=True, timeout=240)
    require_rejection(result, "forged Aeneas module certificate", mode="kernel-false-claim")
print(f"Aeneas unit validator rejected {len(mutations)} mutations; kernel rejected forged certificate.", flush=True)
