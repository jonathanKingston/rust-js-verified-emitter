"""Certify Aeneas fixture units with the generic checker, as emitted by the
compact-control emitter and by the default emitter.

usage: certify_aeneas_units.py ROOT BUNDLE OUT EMITTER DEFAULT_EMITTER_PATH SCALAR_MJS

For each fixture below, compiles the Rust source with Charon and Aeneas,
exports each listed function with proof/RunAeneasScalar.lean, emits it with
EMITTER (the compact-control scalar-unit-emit) and runs
proof/ValidateAeneasJsMain.lean. Every listed export must be certified and its
certificate must pass Lean's kernel. Then each applicable edit in MUTATIONS is
applied to each module, and the kernel must refute the edited certificate.

With DEFAULT_EMITTER_PATH (llbc-emit-js) and SCALAR_MJS (the Lean-generated scalar
runtime its modules import), each fixture in DEFAULT_EMITTER is instead compiled to
one module the way tools/compile_crate.sh compiles a user's crate, and every
listed export of that module must be certified against its Aeneas tree in the
same way. Edits in DEFAULT_MUTATIONS are applied inside the functions the export reaches
(the exported function and its callees, such as closure bodies).
Run with the build's oleans and the Aeneas library on LEAN_PATH.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

# name, Rust source, crate, Aeneas namespace, exports that must certify
FIXTURES = [
    ("Loops", "tools/aeneas_loop_fixture.rs", "loop_proof_source", "LoopProof",
     ["rotate", "flip", "classify", "record", "calls", "captured", "nested", "guarded"]),
    ("Options", "tools/llbc_optional_scalar_fixture.rs", "optional_scalar_fixture", "OptionSource",
     ["read", "wrap", "either"]),
    ("ByteMatches", "tools/aeneas_byte_matches_fixture.rs", "aeneas_byte_matches_fixture", "ByteMatchSource",
     ["boundary", "grouped", "returning", "looping", "local"]),
    ("DefaultLoops", "tools/default_emitter_fixture.rs", "default_emitter_fixture", "DefaultSource",
     ["pick", "clamp", "rotate", "captured", "flip", "classify", "calls", "nested"]),
    ("Branching", "tools/branching.rs", "branching", "BranchingSource",
     ["equal_u32", "different_u32", "equal_bool", "different_bool"]),
    ("GuardOrder", "tools/guard_order.rs", "guard_order", "GuardOrderSource",
     ["guard_order", "comparison_order", "false_only"]),
    ("CheckedAdd", "tools/checked_add.rs", "checked_add", "CheckedAddSource", ["checked_add"]),
    ("ByteIndex", "tools/byte_index.rs", "byte_index", "ByteIndexSource", ["read_byte"]),
    ("Closures", "tools/aeneas_closure_fixture.rs", "aeneas_closure_fixture", "ClosureSource",
     ["direct", "captured", "chained", "picked"]),
]

# Fixtures above emitted by the default emitter (llbc-emit-js), whole crate at a
# time as tools/compile_crate.sh compiles them, instead of the compact-control one.
DEFAULT_EMITTER = {"DefaultLoops", "Branching", "GuardOrder", "CheckedAdd", "ByteIndex", "Closures"}

KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)", re.S)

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
}

# The default emitter's spellings: checked helpers from scalar.mjs and numbered locals.
DEFAULT_MUTATIONS = {
    "loop bound": (r"\$gt\((\w+), 0\)", r"$gt(\1, 1)"),
    "step changed": (r"\$sub\((\w+), 1\)", r"$sub(\1, 2)"),
    "checked add dropped": (r"\$add\((\w+), 1\)", r"\1"),
    "negation dropped": (r"= !\((\w+)\);", r"= \1;"),
    "literal changed": (r"(\bv\d+ = )(\d+);", lambda m: f"{m.group(1)}{int(m.group(2)) + 1};"),
    "condition negated": (r"if \((v\d+)\) \{", r"if (!\1) {"),
    "returned the other value": (r"(v0 = )(v\d+);(\s*return v0;\n\})", r"\1v1;\3"),
    "subtract made add": (r"\$sub\(", "$add("),
    "comparison flipped": (r"\$lt\(", "$gt("),
}


def run(cmd, env=None, check=True):
    result = subprocess.run([str(c) for c in cmd], env=env, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise AssertionError(f"{cmd[0]} failed\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    return result


def driver(root, env, out, fn, js, extra=()):
    """Write the certificate for export `fn` of module `js`, which imports the modules in `extra`."""
    certificate = out / f"G{fn}.lean"
    modules = [js.name, js, js.name]
    for spec, file in extra:
        modules += [spec, file, file.name]
    result = run(["lean", "-DwarningAsError=true", "--run", root / "proof/ValidateAeneasJsMain.lean", f"G{fn}",
                  certificate, f"{fn}Artifact", out / f"{fn}Artifact.lean", out / f"{fn}.json",
                  out / f"{fn}.manifest.json", js.name, *modules], env, check=False)
    return result, certificate


def kernel(env, out, certificate):
    return run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
                certificate], env, check=False)


def prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports):
    """Compile `source` with Charon and Aeneas and export each listed function's tree.
    Returns the LLBC and the Lean environment that sees the artifacts."""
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
             f"{namespace}.{fn}", unit, artifact, unit.name, "--closed-calls"], env)
        run(["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true", f"--root={out}",
             "-o", out / f"{fn}Artifact.olean", artifact], env)
        (out / f"{fn}.manifest.json").write_text(json.dumps({
            "roots": [f"{namespace}.{fn}"], "exports": [{"name": fn, "function": 0}],
            "boundary": "checked_rust_scalars"}))
    return llbc, env


def certify(root, env, out, label, fn, js, extra=()):
    result, certificate = driver(root, env, out, fn, js, extra)
    if result.returncode != 0 or f"certified: 1 ({fn})" not in result.stdout:
        raise AssertionError(f"{label} was not certified\n{result.stdout}\n{result.stderr}")
    checked = kernel(env, out, certificate)
    if checked.returncode != 0:
        raise AssertionError(f"{label} certificate failed\n{checked.stdout[-3000:]}")
    print(f"{label}: certified", flush=True)


def refuted(root, env, out, label, fn, js, text, mutated, extra=()):
    """The kernel must refute the certificate of the edited module."""
    js.write_text(mutated)
    try:
        result, certificate = driver(root, env, out, fn, js, extra)
        if result.returncode == 0:
            checked = kernel(env, out, certificate)
            if checked.returncode == 0 or not KERNEL_REJECTION.search(checked.stdout + checked.stderr):
                raise AssertionError(f"{fn} mutation {label} was not refused by the kernel\n"
                                     f"{checked.stdout[-3000:]}")
    finally:
        js.write_text(text)
    print(f"  {label}: refused", flush=True)


FUNCTION = re.compile(r"^function (\$\w+)\(.*?^}\n", re.S | re.M)


def reached_spans(text, exported):
    """Start and end of each function the export `exported` reaches through calls, in
    module order: the exported function and, for example, the closure bodies it calls."""
    spans = {m.group(1): (m.start(), m.end()) for m in FUNCTION.finditer(text)}
    seen, todo = set(), [re.search(rf"(\$\w+) as {re.escape(exported)}\b", text).group(1)]
    while todo:
        local = todo.pop()
        if local in seen or local not in spans:
            continue
        seen.add(local)
        start, end = spans[local]
        todo += re.findall(r"(\$f\d+)\(", text[start:end])
    return sorted(spans[local] for local in seen)


def main():
    root, bundle, out_root, emitter, default_emitter, scalar = map(Path, sys.argv[1:7])
    toolchain = re.search(r'channel = "([^"]+)"', (root / "rust-toolchain.toml").read_text()).group(1)
    rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    certified = refused = 0
    for name, source, crate, namespace, exports in FIXTURES:
        if name in DEFAULT_EMITTER:
            continue
        out = out_root / name
        _, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports)
        for fn in exports:
            js = out / f"{fn}.mjs"
            run([emitter, "aeneas", out / f"{fn}.json", out / f"{fn}.manifest.json", js])
            certify(root, env, out, f"{name}.{fn}", fn, js)
            certified += 1
            text = js.read_text()
            for label, (pattern, replacement) in MUTATIONS.items():
                mutated, count = re.subn(pattern, replacement, text, count=1)
                if count == 0:
                    continue
                refuted(root, env, out, label, fn, js, text, mutated)
                refused += 1
    for name, source, crate, namespace, exports in FIXTURES:
        if name not in DEFAULT_EMITTER:
            continue
        out = out_root / name
        llbc, env = prepare(root, bundle, rust_env, out, name, source, crate, namespace, exports)
        # One module for the whole crate, as tools/compile_crate.sh writes it.
        bindings = out / "bindings.json"
        bindings.write_text(json.dumps({"exports": {fn: fn for fn in exports}, "imports": {}}))
        js = out / "default.mjs"
        run([default_emitter, llbc, js, bindings])
        runtime = out / "scalar.mjs"
        runtime.write_bytes(scalar.read_bytes())
        extra = [("./scalar.mjs", runtime)]
        text = js.read_text()
        for fn in exports:
            certify(root, env, out, f"{name}.{fn} (default emitter)", fn, js, extra)
            certified += 1
            for label, (pattern, replacement) in DEFAULT_MUTATIONS.items():
                # The first match in code the export reaches.
                for start, end in reached_spans(text, fn):
                    body, count = re.subn(pattern, replacement, text[start:end], count=1)
                    if count:
                        break
                if count == 0:
                    continue
                refuted(root, env, out, label, fn, js, text, text[:start] + body + text[end:], extra)
                refused += 1
    print(f"aeneas units: {certified} exports certified, {refused} mutations refused.", flush=True)


if __name__ == "__main__":
    main()
