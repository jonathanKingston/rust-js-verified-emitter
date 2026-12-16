"""Certify Aeneas fixture units emitted by the compact-control emitter with the generic checker.

usage: certify_aeneas_units.py ROOT BUNDLE OUT EMITTER [--only NAME[,NAME...]]

For each fixture below, compiles the Rust source with Charon and Aeneas,
exports each listed function with proof/RunAeneasScalar.lean, emits it with
EMITTER (the compact-control scalar-unit-emit) and runs
proof/ValidateAeneasJsMain.lean. Every listed export must be certified and its
certificate must pass Lean's kernel. Then each applicable edit in MUTATIONS is
applied to each module, and the kernel must refute the edited certificate.
--only certifies just the named fixtures, so one construct can be checked alone.
Run with the build's oleans and the Aeneas library on LEAN_PATH.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

# name, Rust source, crate, Aeneas namespace, exports that must certify[, extra exporter flags]
FIXTURES = [
    ("Loops", "tools/aeneas_loop_fixture.rs", "loop_proof_source", "LoopProof",
     ["rotate", "flip", "classify", "record", "calls", "captured", "nested", "guarded", "snapshot"]),
    ("Options", "tools/llbc_optional_scalar_fixture.rs", "optional_scalar_fixture", "OptionSource",
     ["read", "wrap", "either"]),
    ("ByteMatches", "tools/aeneas_byte_matches_fixture.rs", "aeneas_byte_matches_fixture", "ByteMatchSource",
     ["boundary", "grouped", "returning", "looping", "local"]),
    ("Enums", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["zero", "empty_filter", "owned_zero", "refuse_drop"]),
    ("Unsigned", "tools/aeneas_unsigned_fixture.rs", "aeneas_unsigned_fixture", "UnsignedSource",
     ["byte_identity", "byte_constant", "widen", "narrow", "byte_equal", "byte_different", "byte_less",
      "byte_less_equal", "byte_greater", "byte_greater_equal", "call_narrow", "snapshot"]),
    ("Nested", "tools/aeneas_nested_record_fixture.rs", "aeneas_nested_record_fixture", "NestedSource",
     ["pair", "choose"]),
    # Field-less enum matches are exported only on request (--scalar-enum-match), as are
    # `e as u32` and helpers taking an enum (`OwnedAction::discriminant`, `borrowed`).
    ("EnumMatches", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["dispatch", "code", "owned_method", "owned_free", "borrowed_owned"], ["--scalar-enum-match"]),
    ("Results", "tools/aeneas_result_fixture.rs", "aeneas_result_fixture", "ResultSource",
     ["or_zero", "code", "either"]),
    # `TryFrom<u32>` for a field-less enum: a `Result<Enum, ()>` matched in the caller.
    ("TryFrom", "tools/try_from_enum.rs", "try_from_enum", "TryFromSource",
     ["classify", "remapped"], ["--scalar-enum-match"]),
    # Payload enums inside a function, lowered to tagged records (`tag` + one slot per field),
    # and returned at the boundary as the default emitter's `{ $tag: "Variant", field: value }`.
    ("PayloadEnum", "tools/payload_enum.rs", "payload_enum", "PayloadSource",
     ["tagged_size", "shape"], ["--scalar-enum-match"]),
]

KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)"
    # A refuted check stops the elaborator at `kernelOnly` (see AeneasJsCoreCheck.kernelOnly).
    r"|failed to reduce\s+@decide\s*\(AeneasJsCoreCheck\.kernelOnly\s*\(AeneasJsCoreCheck\.chkT", re.S)

# label: (pattern, replacement); applied once, to the first match, where the pattern matches.
MUTATIONS = {
    "negation flipped": (r"=== false", "=== true"),
    "loop bound": (r"> 0\b", "> 1"),
    "assigned state": (r"(\$\w+ = )(\d+);(\s*continue)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};{m.group(3)}"),
    "result order": (r"\[(\$\w+), (\$\w+)\];\n(\s*)return", r"[\2, \1];\n\3return"),
    "constant changed": (r"(const \$\w+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "state updates swapped": (r"(\$\w+) = (\$\w+);\n(\s*)(\$\w+) = (\$\w+);\n(\s*)continue",
                              r"\1 = \5;\n\3\4 = \2;\n\6continue"),
    "null test flipped": (r"([!=])== null", lambda m: ("===" if m.group(1) == "!" else "!==") + " null"),
    "payload field renamed": (r'\["value"\]:', '["other"]:'),
    "none made some": (r"(const \$\w+ = )null;", r'\1{ ["value"]: 0 };'),
    "u8 guard widened": (r"> 255\b", "> 256"),
    "unit made a number": (r"(const \$\w+ = )void 0;(\s*return)", r"\g<1>0;\2"),
    "join break dropped": (r"\n\s*break \$\w+_join;", ""),
    "u8 cast narrowed": (r"% 256;", "% 255;"),
    "nested field renamed": (r'\["before"\]:', '["first"]:'),
    "nested fields swapped": (r"(\$\w+_record)\[0\]\),\n", r"\1[1]),\n"),
    "enum arm result": (r"= 71;", "= 72;"),
    # `OwnedAction::End` / `Filter::Completed` is `u32::MAX`.
    "enum discriminant changed": (r"(const \$\w+ = )0xffffffff;", r"\g<1>0xfffffffe;"),
    # The nested helper's assert!: `99` is the rejected code.
    "assert code": (r"= 99;", "= 98;"),
    "result arm flipped": (r"\[true, ", "[false, "),
    "result test inverted": (r"if \((!?)(\$\w+)\[0\]\)", lambda m: f"if ({'' if m.group(1) else '!'}{m.group(2)}[0])"),
    "result payload slot": (r"(\$\w+)\[1\];", r"\1[0];"),
    # `Rect { w, h }` reads slots 2 and 3; read the `Circle` slot instead of `w`.
    "payload slot moved": (r"(\$\w+_argument)\[2\];(\s*const \$\w+ = \$\w+_argument\[3\];)", r"\1[1];\2"),
    # The `Empty` arm compares the tag with 1 (`Rect`) before falling through.
    "payload tag changed": (r"(const \$\w+ = )1;(\s*const \$\w+ = \$\w+ === \$\w+;)", r"\g<1>2;\2"),
    # At the boundary: the variant name, a field name, the slot a field shows and the tag tested.
    "boundary variant renamed": (r'\["\$tag"\]: "Rect"', '["$tag"]: "Rectangle"'),
    "boundary field renamed": (r'\["w"\]:', '["width"]:'),
    "boundary slot moved": (r'(\["w"\]: \$\w+)\[2\]', r"\1[3]"),
    "boundary tag test": (r"(\$\w+_record\[0\] === )1\)", r"\g<1>2)"),
}


# Edits that keep the module's meaning, so the kernel rightly accepts them.
EQUIVALENT = {
    # Both fields of `Snapshot` hold the argument, so swapping them changes nothing.
    ("Unsigned", "snapshot", "result order"),
    # `flag` returns Ok(true) or Err(false): each payload equals its tag.
    ("Results", "either", "result payload slot"),
    # `classify` and `remapped` never read the `Err` payload (a unit), so which slot it copies changes nothing.
    ("TryFrom", "classify", "result payload slot"),
    # The unit returned by `check_rejection` is discarded by its caller.
    ("TryFrom", "remapped", "unit made a number"),
    ("TryFrom", "remapped", "result payload slot"),
    # `dispatch` sends `Completed` to its last arm, which any value but 0 and 8 also reaches.
    ("EnumMatches", "dispatch", "enum discriminant changed"),
}


def payload_views(llbc, unit):
    """The payload enum a unit's root returns, shown as the Rust enum the LLBC declares:
    variants in declaration order with their field names (`_0`, … when positional)."""
    enums = {}
    for decl in json.loads(llbc.read_text())["translated"]["type_decls"]:
        if decl and isinstance(decl.get("kind"), dict) and "Enum" in decl["kind"]:
            short = decl["item_meta"]["name"][-1]["Ident"][0]
            enums[short] = [[v["name"], [f.get("name") or f"_{i}" for i, f in enumerate(v["fields"])]]
                            for v in decl["kind"]["Enum"]]
    views = []
    document = json.loads(unit.read_text())
    # Only a root that returns the enum shows it at the boundary.
    shown = document["functions"][0]["result"]
    for index, record in enumerate(document.get("records", [])):
        if shown != {"record": index}:
            continue
        variants = enums.get(record["name"].split(".")[-1])
        slots = [f"{v}_{i}" for v, keys in variants or [] for i in range(len(keys))]
        if variants and [f["name"] for f in record["fields"]] == ["tag", *slots]:
            views.append({"record": index, "variants": variants})
    return views


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise AssertionError(f"{cmd[0]} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def driver(root, env, out, fn, js):
    certificate = out / f"G{fn}.lean"
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean", f"G{fn}",
                  certificate, f"{fn}Artifact", out / f"{fn}Artifact.lean", out / f"{fn}.json",
                  out / f"{fn}.manifest.json", js.name, js.name, js, js.name], env, check=False)
    return result, certificate


def kernel(env, out, certificate):
    return run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                certificate], env, check=False)


def main():
    root, bundle, out_root, emitter = map(Path, sys.argv[1:5])
    only = None
    if sys.argv[5:6] == ["--only"] and len(sys.argv) == 7:
        only = set(sys.argv[6].split(","))
        unknown = only - {fixture[0] for fixture in FIXTURES}
        if unknown:
            raise SystemExit(f"unknown fixtures: {', '.join(sorted(unknown))}")
    elif len(sys.argv) != 5:
        raise SystemExit(__doc__)
    toolchain = re.search(r'channel = "([^"]+)"', (root / "rust-toolchain.toml").read_text()).group(1)
    rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    certified = refused = 0
    for name, source, crate, namespace, exports, *flags in FIXTURES:
        if only is not None and name not in only:
            continue
        flags = flags[0] if flags else []
        out = out_root / name
        out.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, LEAN_PATH=f"{out}:{os.environ.get('LEAN_PATH', '')}")
        llbc = out / f"{name}.llbc"
        run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
             f"--dest-file={llbc}", "--", f"--crate-name={crate}", "--crate-type=lib", "--edition=2024",
             "-C", "overflow-checks=on", root / source], rust_env)
        run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", out, "-namespace", namespace], rust_env)
        run(["lean", "-DwarningAsError=true", f"--root={out}", "-o", out / f"{name}.olean", out / f"{name}.lean"], env)
        for fn in exports:
            unit, artifact = out / f"{fn}.json", out / f"{fn}Artifact.lean"
            run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunAeneasScalar.lean", name,
                 f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls", *flags], env)
            run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                 "-o", out / f"{fn}Artifact.olean", artifact], env)
            manifest = {"roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
                        "boundary": "checked_rust_scalars"}
            views = payload_views(llbc, unit)
            if views:
                manifest["payload_views"] = views
            (out / f"{fn}.manifest.json").write_text(json.dumps(manifest))
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", unit, out / f"{fn}.manifest.json", js])
            result, certificate = driver(root, env, out, fn, js)
            if result.returncode != 0 or f"certified: 1 ({fn})" not in result.stdout:
                raise AssertionError(f"{name}.{fn} was not certified\n{result.stdout}\n{result.stderr}")
            checked = kernel(env, out, certificate)
            if checked.returncode != 0:
                raise AssertionError(f"{name}.{fn} certificate failed\n{checked.stdout[-3000:]}")
            certified += 1
            print(f"{name}.{fn}: certified", flush=True)
            text = js.read_text()
            for label, (pattern, replacement) in MUTATIONS.items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0 or (name, fn, label) in EQUIVALENT:
                    continue
                js.write_text(mutated)
                try:
                    result, certificate = driver(root, env, out, fn, js)
                    if result.returncode == 0:
                        checked = kernel(env, out, certificate)
                        if checked.returncode == 0 or not KERNEL_REJECTION.search(checked.stdout + checked.stderr):
                            raise AssertionError(f"{name}.{fn} mutation {label} was not refused by the kernel\n"
                                                 f"{checked.stdout[-3000:]}")
                finally:
                    js.write_text(text)
                refused += 1
                print(f"  {label}: refused", flush=True)
    print(f"aeneas units: {certified} exports certified, {refused} mutations refused.", flush=True)


if __name__ == "__main__":
    main()
