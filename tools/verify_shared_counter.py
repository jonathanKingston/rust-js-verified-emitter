"""Replay the unchanged counter entry points against just the two shared modules."""
from functools import partial
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


def stage(site, inputs):
    report = json.loads((inputs / "report.json").read_text())
    (site / "browser").mkdir()
    (site / "dist").mkdir()
    # Keep the original relative imports and npm import map. This document
    # root contains no production build, HTTP fallback or module rewrite.
    for name in ("test.html", "index.html", "main.mjs", "host.mjs"):
        shutil.copyfile(ROOT / "browser" / name, site / "browser" / name)
    shutil.copytree(ROOT / "node_modules/d3-format", site / "node_modules/d3-format")
    hashes = {}
    for name in ("counter", "host"):
        receipt = report["modules"][name]["whole"]
        for suffix, key in (("mjs", "js"), ("d.mts", "declarations")):
            data = (inputs / "comparison" / f"{name}.whole.{suffix}").read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            if digest != receipt[key]:
                raise ValueError(f"changed shared module {name}.{suffix}")
            dest = site / "dist" / f"{name}.{suffix}"
            dest.write_bytes(data)
            hashes[dest.name] = digest
    return hashes


def verify_shared_counter_browser(chrome, no_sandbox, inputs):
    evidence = inputs / "counter-browser"
    with tempfile.TemporaryDirectory() as folder:
        site = Path(folder)
        hashes = stage(site, inputs)
        handler = partial(Handler, directory=site)
        with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                url = f"http://127.0.0.1:{server.server_port}/browser/test.html"
                flags = ["--no-sandbox"] if no_sandbox else []
                subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome,
                                url, "BROWSER PASS", "Waiting for demo", evidence, *flags],
                               check=True, timeout=45)
            finally:
                server.shutdown()
                thread.join()
        (inputs / "counter-browser.json").write_text(json.dumps(hashes, indent=2) + "\n")
        print("Shared counter and host passed the original browser entry, npm formatting, "
              "bounds, both synchronous panic cases and subsequent clicks.", flush=True)
