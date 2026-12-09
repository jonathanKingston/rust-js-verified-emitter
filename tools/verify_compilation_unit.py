"""Shared-module parity, generic fresh extraction and proof mutation checks."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

stage, root, bundle = map(Path, sys.argv[1:])
emitter = root / "target/emitter/debug/scalar-unit-emit"
exporter = root / "proof/ExportAeneasScalar.lean"

rust_env = dict(os.environ, RUSTUP_TOOLCHAIN=re.search(r'^channel = "([^"]+)"$', (root / "rust-toolchain.toml").read_text(), re.M)[1])
# lake env on macOS exposes Lean's LLVM; Rust/Charon need their own LLVM.
for key in ["DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"]:
    rust_env.pop(key, None)
def run(args, **kwargs):
    if Path(args[0]).name in {"rustc", "charon", "aeneas"}:
        kwargs.setdefault("env", rust_env)
    return subprocess.run(args, check=True, **kwargs)

def refuses(args, output=None, env=None):
    result = subprocess.run(args, capture_output=True, text=True, env=env)
    assert result.returncode != 0, args
    if output:
        assert not output.exists(), output

def manifest(roots, names):
    return {"roots": roots, "exports": [{"name": n, "function": i} for i,n in enumerate(names)], "boundary":"checked_rust_scalars"}

with tempfile.TemporaryDirectory() as folder:
    temp = Path(folder)
    native = temp / "native"
    run(["rustc", "--edition=2021", root / "tools/native.rs", "-o", native])
    for variant in ["counter-aeneas.mjs", "counter-unit-llbc.mjs"]:
        run(["node", root / "tools/scalar_core_parity.mjs", stage / "dist/counter.mjs", stage / "dist" / variant, native])
    # Exact interchange bytes and actual source equivalence are independent gates.
    (temp / "dist").mkdir()
    (temp / "proof/generated").mkdir(parents=True)
    cert = temp / "proof/generated/Extracted.lean"
    original = (stage / "proof/generated/AeneasScalarArtifact.lean").read_text()
    cert.write_text(original)
    tree = (stage / "dist/counter-aeneas.json").read_text()
    (temp / "dist/counter-aeneas.json").write_text(tree.replace('["literal",10]', '["literal",11]', 1))
    refuses(["lean", "-DwarningAsError=true", cert])
    (temp / "dist/counter-aeneas.json").write_text(tree.replace('["literal",10]', '["literal",11]', 1))
    assert '⟨10, by decide⟩' in original
    cert.write_text(original.replace('⟨10, by decide⟩', '⟨11, by decide⟩', 1))
    refuses(["lean", "-DwarningAsError=true", cert])
    print("Kernel rejected tampered functional bytes and source-equivalence witness.", flush=True)

    fixture = temp / "fixture"
    fixture.mkdir()
    (fixture / "dist").mkdir()
    (fixture / "proof/generated").mkdir(parents=True)
    llbc = fixture / "counter.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-name=counter", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", root / "tools/unit_fixture.rs"])
    run([bundle / "aeneas", "-backend", "lean", llbc, "-dest", fixture, "-namespace", "Fixture"])
    model = fixture / "Counter.lean"
    # Synthetic refusal fixtures supplement the freshly extracted Rust fixtures.
    model.write_text(model.read_text() + '\nnamespace Refusal\ndef bound (a : Aeneas.Std.U32) : Aeneas.Std.Result Aeneas.Std.U32 := do\n let x ← a + 1#u32\n x - 1#u32\ndef wide (a : Aeneas.Std.U64) : Aeneas.Std.Result Aeneas.Std.U64 := .ok a\nend Refusal\ndef p0 (a : Aeneas.Std.U32) : Aeneas.Std.Result Aeneas.Std.U32 := .ok a\n')
    env = dict(os.environ, LEAN_PATH=str(fixture) + os.pathsep + os.environ["LEAN_PATH"])
    run(["lean", "-DwarningAsError=true", f"--root={fixture}", "-o", fixture / "Counter.olean", model], env=env)
    declarations=[]
    for name in ["choose", "flag", "answer"]:
        out=fixture / f"dist/{name}.json"
        proof=fixture / f"proof/generated/{name}.lean"
        run(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", f"Fixture.{name}", out, proof, f"../../dist/{name}.json"], env=env)
        run(["lean", "-DwarningAsError=true", proof], env=env)
        declarations += json.loads(out.read_text())["functions"]
    # Root names cannot be captured by generated proof parameter binders.
    out=fixture / "dist/hygiene.json"
    proof=fixture / "proof/generated/hygiene.lean"
    run(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", "p0", out, proof, "../../dist/hygiene.json"], env=env)
    run(["lean", "-DwarningAsError=true", proof], env=env)
    for name in ["Refusal.bound", "Refusal.wide", "Fixture.missing"]:
        out=fixture / "refused.json"
        refuses(["lean", "-DwarningAsError=true", "--run", exporter, "Counter", name, out, fixture / "refused.lean", "dist/refused.json"], out, env)
    combined=fixture / "unit.json"
    combined.write_text(json.dumps({"version":1,"functions":declarations}))
    outputs=[]
    for frontend,source,roots in [("llbc",llbc,["choose","flag","answer"]),("aeneas",combined,["Fixture.choose","Fixture.flag","Fixture.answer"])]:
        config=fixture / f"{frontend}.json"
        config.write_text(json.dumps(manifest(roots,["choose","flag","answer"])))
        out=fixture / f"{frontend}.mjs"
        run([emitter,frontend,source,config,out])
        outputs.append(out)
    driver=fixture / "native.rs"
    driver.write_text(f'#[path={json.dumps(str(root / "tools/unit_fixture.rs"))}] mod fixture;\nfn main(){{for (x,y) in [(0,0),(1,2),(2,1),(u32::MAX,0),(0,u32::MAX),(2147483648,0)]{{for b in [false,true]{{println!("{{}} {{}} {{}} {{}} {{}} {{}}",x,y,b,fixture::choose(b,x,y),fixture::flag(x,b),fixture::answer());}}}}}}')
    native=fixture / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", driver, "-o", native])
    run(["node", "--input-type=module", "--eval", "import{execFileSync}from'node:child_process';import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const rows=execFileSync(process.argv[1],{encoding:'utf8'}).trim().split(String.fromCharCode(10));for(const path of process.argv.slice(2)){const m=await import(pathToFileURL(path));for(const row of rows){const[x,y,b,n,flag,answer]=row.split(' ');assert.equal(m.choose(b==='true',+x,+y),+n);assert.equal(m.flag(+x,b==='true'),flag==='true');assert.equal(m.answer(),+answer)}}",native,*outputs])
    types=fixture / "types.mts"
    types.write_text("import * as a from './aeneas.mjs'; import * as b from './llbc.mjs';\nfor(const m of [a,b]){const n:number=m.choose(true,1,2);const flag:boolean=m.flag(n,true);const c:number=m.answer();void flag;void c;\n// @ts-expect-error Wrong parameter order.\nm.choose(1,true,2);\n// @ts-expect-error Constant takes no arguments.\nm.answer(1);\n}\n")
    run(["node", root / "node_modules/typescript/bin/tsc", "--noEmit", "--strict", "--module", "NodeNext", types])
    print("Fresh Rust/Aeneas/LLBC shared units passed reordered three-argument, Boolean-result and zero-argument fixture parity; unsupported effects/widths refused.", flush=True)
