import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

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

    def snapshot(self):
        return {p.relative_to(self.app): (p.read_bytes(), p.stat().st_mode)
                for p in self.app.rglob("*") if p.is_file()}

    def test_read_only_declaration_preserves_pair_and_fallback(self):
        for old, new in (("default", "shared"), ("shared", "default")):
            with self.subTest(old=old):
                self.run_install(old)
                decl = self.app / "dist/counter.d.mts"
                decl.chmod(0o444)
                before = self.snapshot()
                try:
                    with self.assertRaises(PermissionError):
                        self.run_install(new)
                    self.assertEqual(self.snapshot(), before)
                finally:
                    decl.chmod(0o644)

    def test_publication_failure(self):
        for old, new in (("default", "shared"), ("shared", "default"), ("shared", "shared")):
            for fault in ("second", "declaration", "proof", "fallback", "interrupt"):
                with self.subTest(old=old, new=new, fault=fault):
                    self.run_install(old)
                    # Force both files and the last proof to change on same-mode rebuilds too.
                    for name in ("counter-shared-llbc.mjs", "counter-shared-llbc.d.mts"):
                        path = self.stage / "dist" / name
                        path.write_bytes(path.read_bytes() + b"!")
                    model = self.stage / "Counter.lean"
                    model.write_bytes(model.read_bytes() + b"!")
                    before = self.snapshot()
                    replace = os.replace
                    calls = []
                    interrupted = False

                    def inject(src, dst):
                        nonlocal interrupted
                        calls.append(dst)
                        if fault == "second" and len(calls) == 2:
                            raise OSError("second rename")
                        if fault == "declaration" and dst == self.app / "dist/counter.d.mts":
                            raise OSError("declaration rename")
                        if fault == "proof" and dst == self.app / "proof/generated/Counter.lean":
                            raise OSError("proof rename")
                        replace(src, dst)
                        if fault == "interrupt" and dst == self.app / "dist/counter.mjs" and not interrupted:
                            interrupted = True
                            raise KeyboardInterrupt
                        if fault == "fallback" and self.app / "dist/default" in (src, dst):
                            # Simulate an interrupt after the syscall but before return.
                            if not interrupted:
                                interrupted = True
                                raise KeyboardInterrupt

                    with patch("install_backend.os.replace", inject):
                        with self.assertRaises(KeyboardInterrupt if fault in ("fallback", "interrupt") else OSError):
                            self.run_install(new)
                    self.assertEqual(self.snapshot(), before)
                    self.assertEqual((self.app / "dist/default").exists(), old == "shared")
                    self.run_install(new)

    def test_rollback_failure_retains_recovery_files(self):
        self.run_install("shared")
        before = self.snapshot()
        js = self.app / "dist/counter.mjs"
        replace = os.replace

        def fail(src, dst):
            if dst == js.with_suffix(".d.mts") or (dst == js and src.parent.parent.name == "old"):
                raise OSError("injected failure")
            replace(src, dst)

        with patch("install_backend.os.replace", fail):
            with self.assertRaisesRegex(RuntimeError, "Rollback incomplete"):
                self.run_install("default")
        work, = self.app.glob(".install-*")
        self.assertEqual((work / "old/dist/counter.mjs").read_bytes(), before[Path("dist/counter.mjs")][0])
        self.assertEqual((self.app / "dist/default/counter.mjs").read_text(), "counter.mjs")

    def test_failed_stage_preserves_package(self):
        self.run_install("shared")
        before = self.snapshot()
        write = Path.write_bytes
        calls = []

        def fail_second(path, data):
            calls.append(path)
            if len(calls) == 2:
                raise OSError("full disk")
            return write(path, data)

        with patch.object(Path, "write_bytes", fail_second):
            with self.assertRaisesRegex(OSError, "full disk"):
                self.run_install("default")
        self.assertEqual(self.snapshot(), before)

    def test_preserve_modes_and_unrelated_files(self):
        self.run_install("default")
        js = self.app / "dist/counter.mjs"
        js.chmod(0o640)
        other = self.app / "proof/generated/GenericAeneasCounter.lean"
        other.write_text("checked elsewhere")
        for mode in ("shared", "shared", "default", "default"):
            self.run_install(mode)
            self.assertEqual(js.stat().st_mode & 0o777, 0o640)
            self.assertEqual(other.read_text(), "checked elsewhere")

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
