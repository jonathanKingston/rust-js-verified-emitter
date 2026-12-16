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
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_validation import require_rejection

# name, Rust source, crate, Aeneas namespace, exports that must certify[, extra exporter flags]
FIXTURES = [
    ("Fields", "tools/aeneas_field_arithmetic.rs", "fields", "FieldsSource",
     ["difference", "plus", "across", "offset", "sum"]),
    ("Loops", "tools/aeneas_loop_fixture.rs", "loop_proof_source", "LoopProof",
     ["rotate", "flip", "classify", "record", "calls", "captured", "nested", "guarded"]),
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
    # Field-less enum matches are exported only on request (--scalar-enum-match).
    ("EnumMatches", "tools/llbc_fieldless_enum_fixture.rs", "fieldless_enum_fixture", "EnumSource",
     ["dispatch"], ["--scalar-enum-match"]),
    ("Results", "tools/aeneas_result_fixture.rs", "aeneas_result_fixture", "ResultSource",
     ["or_zero", "code", "either"]),
    ("Moves", "tools/aeneas_text_moves.rs", "moves", "MoveSource", ["keep", "plus", "minus"]),
    ("Bytes", "tools/aeneas_literal_bytes.rs", "bytes", "ByteSource",
     ["bytes_head", "second", "large", "at_max", "table_const", "table_arg"]),
]

KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)", re.S)

# label: (pattern, replacement); applied once, to the first match, where the pattern matches.
MUTATIONS = {
    "negation flipped": (r"=== false", "=== true"),
    "loop bound": (r"> 0\b", "> 1"),
    "assigned state": (r"(\$\w+ = )(\d+);(\s*continue)", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};{m.group(3)}"),
    "result order": (r"\[(\$\w+), (\$\w+)\];\n(\s*)return", r"[\2, \1];\n\3return"),
    "hex constant changed": (r"(const \$\w+ = )(0x[0-9a-f]+);",
                             lambda m: f"{m.group(1)}{hex(int(m.group(2), 16) ^ 1)};"),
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
    "result arm flipped": (r"\[true, ", "[false, "),
    "result test inverted": (r"if \((!?)(\$\w+)\[0\]\)", lambda m: f"if ({'' if m.group(1) else '!'}{m.group(2)}[0])"),
    "result payload slot": (r"(\$\w+)\[1\];", r"\1[0];"),
}


# Edits that keep the module's meaning, so the kernel rightly accepts them.
EQUIVALENT = {
    # Both fields of `Snapshot` hold the argument, so swapping them changes nothing.
    ("Unsigned", "snapshot", "result order"),
    # `flag` returns Ok(true) or Err(false): each payload equals its tag.
    ("Results", "either", "result payload slot"),
}


# These fixtures require the original target header as well as the exact
# LLBC and Lean text. RunAeneasScalar checks the platform width itself.
BYTE_SOURCES = {"tools/aeneas_literal_bytes.rs"}
TEXT_MOVES = {("tools/aeneas_text_moves.rs", "keep")}

# The scalar-only companion uses the general symbolic executor. Every
# record export additionally needs matching original field order and access.
FIELD_READS = {("tools/aeneas_field_arithmetic.rs", fn)
               for fn in ("difference", "sum", "offset", "across")}
FIELD_MUTATIONS = {
    "rejects zero": (r"(\$\w+_number >= )0\b", r"\g<1>1"),
    "wrong field": (r'(\$\w+_observed = \$\w+_receiver\[")([xy])("\];)',
                    lambda m: m[1] + ("y" if m[2] == "x" else "x") + m[3]),
    "wrong operator": (r"(\$\w+_left )([+-])( \$\w+_right;)",
                       lambda m: m[1] + ("-" if m[2] == "+" else "+") + m[3]),
}

# Swapping the reads in sum preserves ordinary integer addition but changes
# the order in which an aliased input, an accessor or a throw is observed.
TWO_READ_MUTATIONS = {
    **FIELD_MUTATIONS,
    "operands read in reverse": (
        r"(const \$\w+_value = )(\$\w+_observe\(\$\w+_argument\))"
        r"(;\s*const \$\w+_value = )(\$\w+_observe\(\$\w+_argument\));", r"\1\4\3\2;"),
}
TARGET64_SOURCES = BYTE_SOURCES | {source for source, _ in TEXT_MOVES | FIELD_READS}
PRIVATE_TABLES = {("tools/aeneas_literal_bytes.rs", fn) for fn in ("table_const", "table_arg")}


def target64(out, name, llbc):
    module = out / f"{name}.lean"
    raw, source = llbc.read_bytes(), module.read_bytes()
    target, = json.loads(raw)["translated"]["target_information"]
    if target["value"]["target_pointer_size"] != 8:
        raise AssertionError("bound fixture requires a 64-bit Charon target")
    header = out / "target.json"
    header.write_text(json.dumps({
        "version": 1, "module_name": name, "target_key": target["key"],
        "pointer_bytes": 8, "lean_pointer_bits": 64,
        "llbc_bytes": len(raw), "llbc_sha256": sha256(raw).hexdigest(),
        "lean_bytes": len(source), "lean_sha256": sha256(source).hexdigest()}))
    return ["--source-target64", header, llbc, module], {
        "source_artifacts": {"module_name": name, "llbc": raw.decode(), "lean_module": source.decode()}}


# These tests target the independent out-of-bounds theorem. Require an
# actual refutation at the guard claim even when the in-bounds checker passes.
BYTE_MUTATIONS = {
    "missing length guard": (
        r"if \(\$\w+ >= \$\w+\.length\) \{\s*throw new Error\(\"Rust panic\"\);\s*\} else \{\}", ""),
    "different read index": (r"(\$\w+)\[\$\w+\];", r"\1[2];"),
    "different dynamic index": (r"(const \$\w+ = \$\w+)\[\$\w+\];",
                                r"const $changedIndex = 2;\n\t\1[$changedIndex];"),
    "off by one": (r"(\$\w+) >= (\$\w+\.length)", r"\1 > \2"),
}
GUARD_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+AeneasJsCoreCheck\.guardedLiteral"
    r"|\(kernel\) application type mismatch.*?decide\s*\(AeneasJsCoreCheck\.guardedLiteral", re.S)


# A private table read only observes the selected element. Editing the
# first constant, for example, can be invisible. Change the actual slot
# and substitute a different table element in the result instead.
TABLE_MUTATIONS = {
    "wrong slot": (r"(\$\w+)\[[12]\];", r"\1[0];"),
    "wrong element": (r"(\[\s*)(\$\w+)(,\s*)\$\w+(,\s*)\$\w+(\s*\];)", r"\1\2\3\2\4\2\5"),
}


# These edits keep the input parseable. A refusal must be at the
# resolved wrapper/worker claim, never a stale byte or syntax error.
TEXT_MUTATIONS = {
    "well-formedness skipped": (r"[\w$]+\.isWellFormed\(\)", "true"),
    "wrong type guard": (r'=== "string"', '=== "boolean"'),
    "wrong argument": (r"(return [\w$]+\()[\w$]+(\);)", r'\1""\2'),
    "wrong return": (r"return [\w$]+;", 'return "";'),
    "recursive redirect": (r"(function ([\w$]+)\([\w$]+\) \{\s*if \(!\(typeof [^}]+\} else \{\}\s*return )[\w$]+\(",
                           r"\1\2("),
}


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise AssertionError(f"{cmd[0]} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def driver(root, env, out, fn, js):
    certificate = js.with_name(f"G{fn}.lean")
    if certificate.exists():
        raise AssertionError(f"certificate already exists: {certificate}")
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean", f"G{fn}",
                  certificate, f"{fn}Artifact", out / f"{fn}Artifact.lean", out / f"{fn}.json",
                  out / f"{fn}.manifest.json", js.name, js.name, js, js.name], env, check=False)
    expected = f"Aeneas exports certified: 1 ({fn}); not certified: 0.\n"
    if (result.returncode != 0 or result.stderr or result.stdout != expected
            or not certificate.is_file()):
        raise AssertionError(f"{fn} certificate generation failed (exit {result.returncode})\n"
                             f"{result.stdout}{result.stderr}")
    return certificate


def kernel(env, out, certificate):
    return run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                certificate], env, check=False)


def require_kernel_refusal(checked, certificate, label, *, guard=None, require_guard=False, move=None, field=None):
    diagnostic = require_rejection(checked, label)
    # Require the exact symbolic execution, translation or byte guard proof.
    # A parser, import or exact-byte error is not a refuted translation.
    lines = certificate.read_text().splitlines()
    failures = list(re.finditer(r"^(.+?\.lean):(\d+):\d+: error:", diagnostic, re.M))
    if not failures or diagnostic.count("error:") != len(failures):
        raise AssertionError(f"{label}: unexpected certificate errors\n{diagnostic}")
    guard_refused = False
    for i, failure in enumerate(failures):
        number = int(failure[2])
        end = failures[i + 1].start() if i + 1 < len(failures) else len(diagnostic)
        if (Path(failure[1]).resolve() != certificate.resolve() or not 3 <= number <= len(lines)
                or lines[number - 1].strip() != "decide +kernel"):
            raise AssertionError(f"{label}: unexpected proof failure site\n{diagnostic}")
        theorem = lines[number - 3]
        message = diagnostic[failure.end():end]
        if field is not None:
            prop = f"e0_{field}_valid = true"
            # decide +kernel reports either the false proposition or, when
            # the elaborator stops rendering it, the original kernel mismatch.
            expected = (f"Tactic `decide` proved that the proposition {prop} is false",
                        "(kernel) application type mismatch id (Eq.refl true) "
                        "argument has type true = true but function has type "
                        f"decide ({prop}) = true → decide ({prop}) = true")
            if (theorem != f"theorem e0_{field}_record :" or lines[number - 2] != f"    {prop} := by"
                    or not " ".join(message.split()).startswith(expected)):
                raise AssertionError(f"{label}: expected a refuted record boundary check\n{diagnostic}")
            continue
        if move is not None:
            prop = f'(TextMove.check program "{move}.mjs" "{move}").isSome = true'
            if (theorem != f"theorem e0_{move}_move : (JsCore.TextMove.check"
                    or lines[number - 2] != f'    program "{move}.mjs" "{move}").isSome = true := by'
                    or not " ".join(message.split()).startswith(
                        f"Tactic `decide` proved that the proposition {prop} is false")):
                raise AssertionError(f"{label}: expected a refuted String move claim\n{diagnostic}")
        elif (guard is not None
                and theorem == f"theorem e0_{guard}_guard : AeneasJsCoreCheck.guardedLiteral"
                and GUARD_REJECTION.search(message)):
            guard_refused = True
        elif not (re.fullmatch(r"theorem e0_\w+_(?:computes|checks) :.*", theorem)
                  and KERNEL_REJECTION.search(message)):
            raise AssertionError(f"{label}: expected a kernel refutation of the translation\n{diagnostic}")
    if require_guard and not guard_refused:
        raise AssertionError(f"{label}: guard disagreement was not proved")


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
        target_flags, bindings = target64(out, name, llbc) if source in TARGET64_SOURCES else ([], {})
        for fn in exports:
            table = (source, fn) in PRIVATE_TABLES
            literal = source in BYTE_SOURCES and not table
            move = (source, fn) in TEXT_MOVES
            bound = source in BYTE_SOURCES or move or (source, fn) in FIELD_READS
            unit, artifact = out / f"{fn}.json", out / f"{fn}Artifact.lean"
            run(["lean", "-DwarningAsError=true", "--run", root / "proof/RunAeneasScalar.lean", name,
                 f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls", *flags,
                 *(target_flags if bound else [])], env)
            run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                 "-o", out / f"{fn}Artifact.olean", artifact], env)
            (out / f"{fn}.manifest.json").write_text(json.dumps({
                "roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
                "boundary": "checked_rust_text" if move else "checked_rust_scalars",
                **(bindings if bound else {})}))
            field = (source, fn) in FIELD_READS
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", unit, out / f"{fn}.manifest.json", js,
                 *(["--text-values"] if move else []), *(["--live-products"] if field else [])])
            certificate = driver(root, env, out, fn, js)
            checked = kernel(env, out, certificate)
            if checked.returncode != 0:
                raise AssertionError(f"{name}.{fn} certificate failed (exit {checked.returncode})\n"
                                     f"{checked.stdout}{checked.stderr}")
            if literal and f"'G{fn}.e0_{fn}_short' depends on axioms:" not in checked.stdout:
                raise AssertionError(f"{name}.{fn}: short-slice proof missing")
            if (move or field) and (checked.stderr or "sorryAx" in checked.stdout or any(
                    f"'G{fn}.e0_{fn}_{claim}' depends on axioms:" not in checked.stdout
                    for claim in (("agrees", "rejects", "shared") if field and fn == "across" else ("agrees", "rejects")))):
                raise AssertionError(f"{name}.{fn}: incomplete source-bound boundary proof")
            certified += 1
            print(f"{name}.{fn}: certified", flush=True)
            text = js.read_text()
            mutations = {**MUTATIONS, **BYTE_MUTATIONS} if literal else MUTATIONS
            if table:
                mutations = TABLE_MUTATIONS
            if move:
                mutations = TEXT_MUTATIONS
            if field:
                mutations = FIELD_MUTATIONS if fn == "offset" else TWO_READ_MUTATIONS
            for label, (pattern, replacement) in mutations.items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0:
                    if table or move or field or label in BYTE_MUTATIONS:
                        raise AssertionError(f"{name}.{fn}: missing mutation target for {label}")
                    continue
                if (name, fn, label) in EQUIVALENT:
                    continue
                if mutated == text:
                    raise AssertionError(f"{name}.{fn} mutation {label} left the bytes unchanged")
                # Keep the checked JS and its positive certificate intact.
                with tempfile.TemporaryDirectory(dir=out) as scratch:
                    edited = Path(scratch) / js.name
                    edited.write_text(mutated)
                    certificate = driver(root, env, out, fn, edited)
                    checked = kernel(env, edited.parent, certificate)
                    require_kernel_refusal(checked, certificate, f"{name}.{fn} mutation {label}",
                                           guard=fn if literal else None, require_guard=label in BYTE_MUTATIONS,
                                           move=fn if move else None, field=fn if field else None)
                refused += 1
                print(f"  {label}: refused", flush=True)
    print(f"aeneas units: {certified} exports certified, {refused} mutations refused.", flush=True)


if __name__ == "__main__":
    main()
