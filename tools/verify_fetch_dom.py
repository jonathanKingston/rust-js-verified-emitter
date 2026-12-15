"""Compile examples/fetch-dom with the checked DOM host and run it in Chromium.

The example fetches text through js-dom's `Window::fetch_text_with_str`, whose
callback receives `Result<String, DomError>`. The page checks a body, an HTTP
error body, a rejected request and an aborted request after stop.
"""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import shutil
import subprocess
import threading

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = "FETCH DOM PASS"


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def build(bundle, rust_env, temp):
    """Return a site folder with the page, the app and the checked host."""
    run = partial(subprocess.run, check=True)
    oleans = temp / "fetch-dom-lean"
    oleans.mkdir(parents=True, exist_ok=True)
    lean_env = dict(rust_env, LEAN_PATH=str(oleans))
    for module in ["BrowserPlatform", "BrowserWire", "BrowserGuards", "TodoSnapshot", "BrowserJson",
                   "BrowserBoundary"]:
        run(["lean", "-DwarningAsError=true", "--root=proof", "-o", oleans / f"{module}.olean",
             f"proof/{module}.lean"], cwd=ROOT, env=lean_env)
    site = temp / "fetch-dom-site"
    dist = site / "dist"
    dist.mkdir(parents=True, exist_ok=True)
    bindings = temp / "fetch-dom-bindings.json"
    with bindings.open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "bindings"], cwd=ROOT, env=lean_env, stdout=out)
    with (dist / "dom-checked.mjs").open("w") as out:
        run(["lean", "--run", "proof/BrowserBoundary.lean", "js"], cwd=ROOT, env=lean_env, stdout=out)
    llbc = temp / "fetch-dom.llbc"
    run([Path(bundle) / "charon", "cargo", "--merge-crates", "--merged-crate-name", "fetch_dom",
         "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={llbc}",
         "--", "--locked", "-p", "fetch-dom", "-p", "js-dom"],
        cwd=ROOT / "examples/fetch-dom",
        env=dict(rust_env, CARGO_TARGET_DIR=str(ROOT / "target/fetch-dom"),
                 CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true"))
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, dist / "fetch-dom.mjs", bindings], cwd=ROOT)
    for name in ["scalar.mjs", "dom-idl.mjs"]:
        shutil.copyfile(ROOT / "dist" / name, dist / name)
    for name in ["test.html", "message.txt"]:
        shutil.copyfile(ROOT / "browser/fetch-dom" / name, site / name)
    return site


def verify(bundle, rust_env, temp, chrome, no_sandbox):
    site = build(bundle, rust_env, temp)
    handler = partial(QuietHandler, directory=site)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{server.server_port}/test.html"
            evidence = temp / "fetch-dom-chromium"
            flags = ["--no-sandbox"] if no_sandbox else []
            # Fetch needs real time, not Chromium's virtual clock.
            result = subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome, url,
                                     EXPECTED, "WAITING", evidence, *flags],
                                    text=True, capture_output=True, timeout=60)
            if result.returncode or f'<p id="result">{EXPECTED}</p>' not in result.stdout:
                raise SystemExit(f"fetch-dom did not pass:\n{result.stdout}\n{result.stderr}")
        finally:
            server.shutdown()
            thread.join()
    print("Chromium passed js-dom fetch: a body, an HTTP error body, a rejected request "
          "and an aborted request after stop, with inline style set from Rust.")


if __name__ == "__main__":
    import argparse
    import os
    import tempfile
    parser = argparse.ArgumentParser()
    parser.add_argument("--aeneas-dir", type=Path, required=True)
    parser.add_argument("--chrome", required=True)
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    args = parser.parse_args()
    toolchain = next(line.split('"')[1] for line in (ROOT / "rust-toolchain.toml").read_text().splitlines()
                     if line.startswith("channel"))
    with tempfile.TemporaryDirectory() as temp:
        verify(args.aeneas_dir.resolve(), dict(os.environ, RUSTUP_TOOLCHAIN=toolchain), Path(temp),
               args.chrome, args.chrome_no_sandbox)
