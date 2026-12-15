import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from install_backend import CERTIFICATES, RUNTIME, TODO, install


class InstallBackend(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.app = Path(temp.name) / "app"
        self.stage = Path(temp.name) / "stage"
        self.revised = self.stage / "revised-app"
        self.names = (*TODO, *RUNTIME, "counter.mjs", "counter.d.mts",
                      "counter-shared-llbc.mjs", "counter-shared-llbc.d.mts")
        for path in ("dist/default", "proof/generated", "revised-app/dist"):
            (self.stage / path).mkdir(parents=True)
        for name in self.names:
            (self.stage / "dist" / name).write_text(name)
        for name in ("counter.mjs", "scalar.mjs"):
            (self.stage / "dist/default" / name).write_text(name)
        (self.stage / "Counter.lean").write_text("model")
        for name in CERTIFICATES:
            (self.stage / "proof/generated" / f"{name}.lean").write_text(name)
        files = {}
        for name in (*TODO, *RUNTIME):
            data = ("shared-" + name if name in TODO else name).encode()
            (self.revised / "dist" / name).write_bytes(data)
            files["dist/" + name] = hashlib.sha256(data).hexdigest()
        (self.revised / "build.json").write_text(json.dumps(
            dict(complete=True, frontend="llbc", files=files)))

    def run_install(self, mode):
        install(mode, self.app, self.stage, self.revised, self.names)

    def test_shared_then_default(self):
        self.run_install("shared")
        dist = self.app / "dist"
        for name in (*TODO, *RUNTIME, "counter.mjs", "counter.d.mts"):
            self.assertEqual((dist / "default" / name).read_text(), name)
        for ext in ("mjs", "d.mts"):
            self.assertEqual((dist / f"counter.{ext}").read_text(), f"counter-shared-llbc.{ext}")
        for name in TODO:
            self.assertEqual((dist / name).read_text(), "shared-" + name)
        self.run_install("default")
        self.assertFalse((dist / "default").exists())
        for name in self.names:
            self.assertEqual((dist / name).read_text(), name)

    def test_rejection_preserves_live_package(self):
        self.run_install("shared")
        def snapshot():
            return {p: p.read_bytes() for p in self.app.rglob("*") if p.is_file()}
        before = snapshot()
        for mode, name in [("default", "dist/counter.d.mts"),
                           ("shared", "revised-app/dist/todo-dom.d.mts"),
                           ("shared", "proof/generated/CounterArtifact.lean"),
                           ("shared", "dist/default/scalar.mjs")]:
            with self.subTest(name=name):
                path = self.stage / name
                data = path.read_bytes()
                path.unlink()
                with self.assertRaises(FileNotFoundError):
                    self.run_install(mode)
                self.assertEqual(snapshot(), before)
                path.write_bytes(data)
        (self.revised / "dist/todo-app.mjs").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "changed"):
            self.run_install("shared")
        self.assertEqual(snapshot(), before)


if __name__ == "__main__":
    unittest.main()
