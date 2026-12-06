from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def verify_browser(chrome, no_sandbox, profile):
    handler = partial(QuietHandler, directory=ROOT)
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            flags = ["--no-sandbox"] if no_sandbox else []
            url = f"http://127.0.0.1:{server.server_port}/browser/test.html"
            result = subprocess.run(
                [chrome, "--headless", "--disable-gpu", f"--user-data-dir={profile}",
                 "--dump-dom", "--virtual-time-budget=5000", *flags, url],
                text=True, capture_output=True, check=True, timeout=30,
            )
            if '<p id="result">BROWSER PASS</p>' not in result.stdout:
                raise SystemExit(f"Browser did not pass:\n{result.stdout}\n{result.stderr}")
            print("Chromium passed both Rust panic paths and resumed counter clicks in the next task.")
            print("Chromium passed formatting and both counter bounds.")
        finally:
            server.shutdown()
            thread.join()


def verify_rejection(bundle, rust_env, temp):
    llbc = temp / "unsupported.llbc"
    output = temp / "unsupported.mjs"
    subprocess.run(
        [bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", ROOT / "tools/unsupported.rs"],
        cwd=ROOT, check=True, env=rust_env,
    )
    result = subprocess.run(
        [ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / "bindings.json"],
        text=True, capture_output=True,
    )
    if (result.returncode == 0 or output.exists()
            or "remainder: unsupported rvalue: BinaryOp" not in result.stderr):
        raise SystemExit(f"Unsupported arithmetic was not rejected as expected:\n{result.stderr}")
    print("Emitter rejected unsupported Rust remainder during compilation.")


def verify_checked_add(bundle, rust_env, temp):
    llbc = temp / "checked_add.llbc"
    output = temp / "checked_add.mjs"
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
         "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
         ROOT / "tools/checked_add.rs"], env=rust_env)
    run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, output, ROOT / "bindings.json"])
    shutil.copyfile(ROOT / "dist/scalar.mjs", temp / "scalar.mjs")
    run(["node", "tools/checked_add.mjs", output])


def main():
    parser = argparse.ArgumentParser(description="Check Rust, generated JavaScript, Lean and the DOM.")
    parser.add_argument("--aeneas-dir", type=Path, required=True, help="unpacked pinned Aeneas release")
    parser.add_argument("--chrome", required=True)
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    args = parser.parse_args()
    run = partial(subprocess.run, cwd=ROOT, check=True)
    run(["bash", "tools/build.sh", args.aeneas_dir.resolve()])
    print("Lean checked scalar emission, LLBC checked addition, Rust model proofs, "
          "and the counter JavaScript translation certificate.", flush=True)
    run(["node", "tools/scalars.mjs"])
    toolchain = re.search(r'^channel = "([^"]+)"$', (ROOT / "rust-toolchain.toml").read_text(), re.M)[1]
    native_env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    run(["node", "node_modules/typescript/bin/tsc", "--noEmit", "--strict",
         "--module", "NodeNext", "tools/types.mts"])
    print("TypeScript accepted the generated declarations.", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        native = Path(temp) / "counter-native"
        run(["rustc", "--edition=2021", "tools/native.rs", "-o", native], env=native_env)
        run(["node", "tools/compare.mjs", native])
        verify_checked_add(args.aeneas_dir.resolve(), native_env, Path(temp))
        verify_rejection(args.aeneas_dir.resolve(), native_env, Path(temp))
        verify_browser(args.chrome, args.chrome_no_sandbox, Path(temp) / "profile")


if __name__ == "__main__":
    main()
