"""Reject a generated host result type that disagrees with the imported Rust ABI."""
from pathlib import Path
import json
import subprocess
import sys

emitter, llbc, bindings_path = map(Path, sys.argv[1:])
bindings = json.loads(bindings_path.read_text())
bindings["host_signatures"]["dom_hash"][1] = "bool"
bad_bindings = bindings_path.with_name("bad-dom-bindings.json")
bad_bindings.write_text(json.dumps(bindings))
output = bindings_path.with_name("bad-dom.mjs")
run = subprocess.run([emitter, llbc, output, bad_bindings], text=True, capture_output=True)
if not run.returncode or output.exists() or "host signature disagrees" not in run.stderr:
    raise SystemExit(f"Emitter accepted a DOM host signature mismatch:\n{run.stderr}")
print("Emitter rejected changing a checked DOM text result to bool.")
