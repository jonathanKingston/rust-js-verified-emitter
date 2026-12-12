"""Run unchanged public pages using only files from the packaged CLI audit."""
import hashlib
import json
import shutil
import subprocess
import tempfile
import threading
from functools import partial
from http.server import ThreadingHTTPServer
from pathlib import Path

from verify_shared_counter import Handler

ROOT = Path(__file__).resolve().parents[1]


def browser(chrome, flags, work, audit):
    packages = json.loads((audit / "report.json").read_text())["packages"]
    evidence = work / "chromium"
    evidence.mkdir()
    for name in ("revised", "original"):
        original = name == "original"
        source = work / "inputs/original/source" if original else ROOT
        page = audit / "original/site" if original else work / "site"
        shared = packages["original" if original else "production"]["shared"]
        with tempfile.TemporaryDirectory() as folder:
            site = Path(folder) / "site"
            shutil.copytree(page, site)
            if original:
                shutil.copytree(audit / "original/shared/dist", site / "dist", dirs_exist_ok=True)
            expected = {"dist/" + k: v for k, v in shared.items()}
            expected.update(packages[name]["page"])
            if not original:
                expected.update(packages["counter"]["files"])
            for path, digest in expected.items():
                if hashlib.sha256((site / path).read_bytes()).hexdigest() != digest:
                    raise ValueError(f"{name} changed packaged file {path}")
            (site / "tools").mkdir()
            for path in ("browser/todo/test.html", "tools/dom_listener_lifetime_checks.mjs"):
                shutil.copyfile(source / path, site / path)
            pages = [(name, "browser/todo/test.html", "TODO BROWSER PASS", "WAITING")]
            if not original:
                pages.append(("counter", "browser/test.html", "BROWSER PASS", "Waiting for demo"))
            handler = partial(Handler, directory=site)
            with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
                thread = threading.Thread(target=server.serve_forever, daemon=True)
                thread.start()
                try:
                    for label, path, success, pending in pages:
                        url = f"http://127.0.0.1:{server.server_port}/{path}"
                        subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome,
                                        url, success, pending, evidence / label,
                                        "--activate-page", *flags],
                                       check=True, timeout=90, stdout=subprocess.DEVNULL)
                        print(f"Packaged CLI {label} passed the unchanged Chromium page.", flush=True)
                finally:
                    server.shutdown()
                    thread.join()
