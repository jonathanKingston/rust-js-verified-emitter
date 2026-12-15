"""Read and check the entire selected package before writing any live file."""
import hashlib
import json
from pathlib import Path
import shutil
import sys

CERTIFICATES = ("CounterArtifact", "ScannerArtifact", "CoreCounterArtifact",
                "AeneasScalarArtifact", "AeneasCounterArtifact", "SharedLlbcCounterArtifact")
TODO = ("todo-dom.mjs", "todo-dom.d.mts", "todo-app.mjs")
RUNTIME = ("scalar.mjs", "dom-checked.mjs", "dom-idl.mjs", "todo-entry.mjs")


def required(path):
    data = path.read_bytes()
    if not data:
        raise ValueError(f"Empty staged file: {path}")
    return data


def install(backend, app, stage, revised, artifacts):
    if backend not in ("default", "shared"):
        raise ValueError("JS_BACKEND must be default or shared")
    files = {name: required(stage / "dist" / name) for name in artifacts}
    proofs = {f"{name}.lean": required(stage / "proof/generated" / f"{name}.lean")
              for name in CERTIFICATES}
    proofs["Counter.lean"] = required(stage / "Counter.lean")
    if backend == "shared":
        # Keep the legacy counter and its relative import at their checked paths.
        for name in ("counter.mjs", "scalar.mjs"):
            if required(stage / "dist/default" / name) != files[name]:
                raise ValueError(f"Oracle mismatch: {name}")
        for name in (*TODO, *RUNTIME, "counter.mjs", "counter.d.mts"):
            files["default/" + name] = files[name]
        report = json.loads(required(revised / "build.json"))
        if report.get("complete") is not True or report.get("frontend") != "llbc":
            raise ValueError("Incomplete revised LLBC build")
        for name in (*TODO, *RUNTIME):
            data = required(revised / "dist" / name)
            if hashlib.sha256(data).hexdigest() != report["files"]["dist/" + name]:
                raise ValueError(f"Revised artifact changed: {name}")
            if name in RUNTIME and files[name] != data:
                raise ValueError(f"Runtime mismatch: {name}")
            files[name] = data
        for ext in ("mjs", "d.mts"):
            files["counter." + ext] = files["counter-shared-llbc." + ext]

    backup = app / "dist/default"
    if backup.exists():
        shutil.rmtree(backup)
    for root, outputs in ((app / "dist", files), (app / "proof/generated", proofs)):
        for name, data in outputs.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    if backend == "shared":
        print("Shipped TodoMVC and the counter from the shared Core IR -> Oxc backend")


if __name__ == "__main__":
    install(sys.argv[1], *map(Path, sys.argv[2:5]), sys.argv[5:])
