"""Test the opt-in representation for Rust Option and the checked host ABI."""
import json
import subprocess


def verify_typed_host(emitter, llbc, temp):
    bindings = temp / "typed_host.json"
    bindings.write_text(json.dumps({
        "owned_collections": True,
        "imports": {"query_value": ["./typed-host-platform.mjs", "query_value"]},
        "host_signatures": {"query_value": [["u32"], "?text"]},
    }))
    (temp / "typed-host-platform.mjs").write_text("""
export function query_value(index) {
  return index === 1 ? null : {value: "café"};
}
""")
    module = temp / "typed-host.mjs"
    subprocess.run([emitter, llbc, module, bindings], check=True)
    subprocess.run(["node", "--input-type=module", "-e", """
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
const { absent, find } = await import(pathToFileURL(process.argv[1]));
assert.equal(find(0), null);
assert.deepEqual(find(1), {value: null});
assert.deepEqual(find(2), {value: {value: "café"}});
assert.equal(absent(null), true);
assert.equal(absent({value: "x"}), false);
assert.throws(() => absent({value: false}), /Invalid Rust value/);
assert.throws(() => absent(Object.assign([], {value: "x"})), /Invalid Rust value/);
""", module], check=True)
    data = json.loads(bindings.read_text())
    data["host_signatures"]["query_value"] = [["bool"], "?text"]
    bindings.write_text(json.dumps(data))
    wrong = temp / "wrong-host.mjs"
    result = subprocess.run([emitter, llbc, wrong, bindings], text=True, capture_output=True)
    if not result.returncode or wrong.exists() or "host signature disagrees" not in result.stderr:
        raise SystemExit(f"Expected checked host argument mismatch:\n{result.stderr}")
    print("Concrete Rust Option preserves nested absence. Emitter rejected a checked host argument mismatch.")
