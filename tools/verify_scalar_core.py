"""Fresh extraction, genericity/refusal regressions, and opt-in counter parity."""
from pathlib import Path
import json
import subprocess
import tempfile


def verify(root, bundle, rust_env, temp):
    run = lambda args: subprocess.run(args, cwd=root, env=rust_env, check=True)
    emitter = root / "target/emitter/debug/llbc-emit-js"
    source = root / "emitter/tests/scalar_core_fixture.rs"
    llbc = temp / "scalar-fixture.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", source])
    bindings = temp / "scalar-bindings.json"
    bindings.write_text(json.dumps({"scalar_core_root": "adjust"}))
    out = temp / "scalar-fixture.mjs"
    run([emitter, llbc, out, bindings])
    native_source = temp / "scalar-native.rs"
    native_source.write_text(f'#[path={json.dumps(str(source))}] mod fixture;\n'
                             'fn main(){for n in [0,1,2,3,6,7,8,u32::MAX]{for up in [false,true]{'
                             'println!("{} {} {}",n,up,fixture::adjust(n,up));}}}')
    native = temp / "scalar-native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native_source, "-o", native])
    rows = subprocess.check_output([native], text=True).strip().splitlines()
    interpreted = subprocess.check_output([root / "target/emitter/debug/scalar-core-check", llbc, "adjust"],
        input="".join(" ".join(row.split()[:2]) + chr(10) for row in rows), text=True).splitlines()
    assert interpreted == [row.split()[2] for row in rows]
    run(["node", "--input-type=module", "--eval",
         "import{execFileSync}from'node:child_process';import{pathToFileURL}from'node:url';"
         "const m=await import(pathToFileURL(process.argv[1]));"
         "for(const line of execFileSync(process.argv[2],{encoding:'utf8'}).trim().split(String.fromCharCode(10))){"
         "const[n,b,v]=line.split(' ');if(m.adjust(+n,b==='true')!==+v)throw Error(line)}", out, native])
    data = json.loads(llbc.read_text())
    declarations = data["translated"]["fun_decls"]
    decl = next(d for d in declarations if d and any("adjust" in str(p) for p in d["item_meta"]["name"]))
    # Unknown syntax/effects must refuse, even when placed after a return.
    for kind in ["UnknownCoreStatement", {"Call": {}}, {"Loop": {"statements": []}}]:
        mutated = json.loads(llbc.read_text())
        target = next(d for d in mutated["translated"]["fun_decls"] if d and d["def_id"] == decl["def_id"])
        target["body"]["Structured"]["body"]["statements"].append({"kind": kind})
        bad = temp / "bad-scalar.llbc"
        bad.write_text(json.dumps(mutated))
        refused = temp / "refused.mjs"
        result = subprocess.run([emitter, bad, refused, bindings], cwd=root, capture_output=True, text=True)
        if result.returncode == 0 or refused.exists():
            raise AssertionError(f"scalar refusal failed: {kind!r}")
    # A borrow-checker-only read must still name an initialized, typed local.
    mutated = json.loads(llbc.read_text())
    target = next(d for d in mutated["translated"]["fun_decls"] if d and d["def_id"] == decl["def_id"])
    marker = next(s for s in target["body"]["Structured"]["body"]["statements"]
                  if isinstance(s["kind"], dict) and "Borrowck" in s["kind"])
    marker["kind"]["Borrowck"]["FakeRead"]["kind"] = {"Local": 0}
    bad = temp / "uninitialized-fake-read.llbc"
    bad.write_text(json.dumps(mutated))
    result = subprocess.run([emitter, bad, temp / "fake-read.mjs", bindings], cwd=root, capture_output=True)
    assert result.returncode != 0 and not (temp / "fake-read.mjs").exists()
    bindings.write_text('{"scalar_core_root":"missing"}')
    result = subprocess.run([emitter, llbc, temp / "missing.mjs", bindings], cwd=root, capture_output=True)
    assert result.returncode != 0 and not (temp / "missing.mjs").exists()
    # Same native counter source used by the existing verification suite.
    counter_native = temp / "core-counter-native"
    run(["rustc", "--edition=2021", root / "tools/native.rs", "-o", counter_native])
    counter_llbc = temp / "counter-core.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         f"--dest-file={counter_llbc}", "--", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "src/update.rs"])
    bindings.write_text('{"scalar_core_root":"update_mut"}')
    result = subprocess.run([emitter, counter_llbc, temp / "refused-reference.mjs", bindings], cwd=root, capture_output=True)
    assert result.returncode != 0 and not (temp / "refused-reference.mjs").exists()
    rows = subprocess.check_output([counter_native], text=True).strip().splitlines()
    interpreted = subprocess.check_output([root / "target/emitter/debug/scalar-core-check", counter_llbc, "update_count"],
        input="".join(" ".join(row.split()[:2]) + chr(10) for row in rows), text=True).splitlines()
    assert interpreted == [row.split()[2] for row in rows]
    run(["node", root / "tools/scalar_core_parity.mjs", root / "dist/counter.mjs",
         root / "dist/counter-core.mjs", counter_native])
    print("Fresh renamed scalar LLBC/native parity and unsupported-root/effect refusals passed.", flush=True)
