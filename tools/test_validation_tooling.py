"""Fast orchestration/failure/cache tests; no compiler job or network required."""
import argparse
from contextlib import ExitStack, redirect_stdout, redirect_stderr
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import validate
import verify
from validation_timing import Timings


class TimingTests(unittest.TestCase):
    def test_success_and_failure_keep_status(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()):
            with timing.stage("ok"):
                pass
            with self.assertRaisesRegex(ValueError, "original"):
                with timing.stage("bad"):
                    raise ValueError("original")
        self.assertEqual([r["status"] for r in timing.records], ["passed", "failed"])
        self.assertTrue(all(r["seconds"] >= 0 for r in timing.records))
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "nested/report.json"
            timing.write(report)
            self.assertEqual(json.loads(report.read_text())["records"], timing.records)

    def test_subprocess_failure_is_not_swallowed(self):
        with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as error:
            Timings().run([sys.executable, "-c", "raise SystemExit(7)"], check=True)
        self.assertEqual(error.exception.returncode, 7)

    def test_jsonl_profile_includes_pass_and_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            with patch.dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile)), redirect_stdout(io.StringIO()):
                timing = Timings()
                with timing.stage("pass"):
                    pass
                with self.assertRaises(ValueError):
                    with timing.stage("failure"):
                        raise ValueError("expected")
            rows = [json.loads(line) for line in profile.read_text().splitlines()]
            self.assertEqual([r["status"] for r in rows], ["passed", "failed"])
            self.assertTrue(all(r["schema"] == 1 and r["pid"] == os.getpid() for r in rows))

    def test_command_wrapper_exit_status_and_literal_arguments(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            env = dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile))
            # The marker is a literal argument; the wrapper never invokes a shell.
            marker = str(Path(folder) / "must-not-exist")
            result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                     sys.executable, "-c", "import sys; raise SystemExit(7)", f"$(touch {marker})"],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 7)
            self.assertFalse(Path(marker).exists())
            self.assertEqual(json.loads(profile.read_text())["status"], "failed")

    @unittest.skipUnless(os.name == "posix", "Unix signal identity")
    def test_command_wrapper_preserves_signal_identity(self):
        import signal
        for signum in (signal.SIGTERM, signal.SIGKILL):
            with self.subTest(signal=signum):
                result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                         sys.executable, "-c", f"import os; os.kill(os.getpid(), {int(signum)})"],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, -signum)

    def test_interrupt_is_failed(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()), self.assertRaises(KeyboardInterrupt):
            with timing.stage("interrupted"):
                raise KeyboardInterrupt()
        self.assertEqual(timing.records[0]["status"], "failed")


class FocusedTests(unittest.TestCase):
    def run_suite(self, argv):
        with patch.object(validate.TIMINGS, "run") as run, redirect_stdout(io.StringIO()):
            validate.main(argv)
        return run

    def test_each_rust_crate_can_run_without_aeneas(self):
        for crate, manifest in validate.CRATES.items():
            with self.subTest(crate=crate):
                run = self.run_suite(["rust", "--crate", crate])
                self.assertEqual(run.call_count, 1)
                self.assertIn(manifest, run.call_args.args[0])
                self.assertIn("--locked", run.call_args.args[0])

    def test_default_rust_runs_all_four_crates(self):
        self.assertEqual(self.run_suite(["rust"]).call_count, 4)

    def test_models_compile_in_dependency_order_and_fresh_directory(self):
        run = self.run_suite(["lean-models"])
        calls = run.call_args_list
        self.assertEqual([Path(c.args[0][-1]).stem for c in calls], list(validate.MODELS))
        self.assertTrue(all("-DwarningAsError=true" in c.args[0] for c in calls))
        self.assertEqual(len({c.kwargs["env"]["LEAN_PATH"] for c in calls}), 1)
        self.assertIn("CoreScalarJs", validate.MODELS)
        self.assertEqual(validate.MODELS[:2], ("CoreScalar", "CoreUnsignedValues"))
        self.assertIn("CoreArrays", validate.MODELS)
        self.assertIn("CoreRecordStorage", validate.MODELS)
        self.assertLess(validate.MODELS.index("CoreRecordStorage"), validate.MODELS.index("CoreStorageEffects"))
        self.assertLess(validate.MODELS.index("CoreAddJs"), validate.MODELS.index("CoreScalarJs"))
        self.assertFalse(Path(calls[0].kwargs["env"]["LEAN_PATH"]).exists())

    def test_invalid_combinations_fail_before_work(self):
        for argv in (["records"], ["lean-models", "--crate", "core"], ["unknown"]):
            with self.subTest(argv=argv), patch.object(validate, "execute") as execute:
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                    validate.main(argv)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    def test_integration_always_builds_first(self):
        for suite in ("scanner", "branching", "records", "calls"):
            events = []
            with self.subTest(suite=suite), patch.object(validate.TIMINGS, "run", side_effect=lambda *a, **k: events.append("build")):
                with patch.object(verify, f"verify_{suite}", side_effect=lambda *a: events.append("suite")):
                    with redirect_stdout(io.StringIO()):
                        validate.main([suite, "--aeneas-dir", "/test/bundle"])
            self.assertEqual(events, ["build", "suite"])

    def test_build_failure_prevents_suite_and_writes_failed_report(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            failure = subprocess.CalledProcessError(9, "build")
            with patch.object(validate.TIMINGS, "run", side_effect=failure), patch.object(verify, "verify_records") as records:
                with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", "--timings-json", str(report)])
            records.assert_not_called()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")

    def test_full_gate_keeps_all_integration_checks(self):
        events = []
        helpers = ["verify_generated_scalars", "verify_scalar_core", "verify_calls", "verify_branching", "verify_scanner",
                   "verify_typed_host", "verify_numeric_enum", "verify_try_from_enum",
                   "verify_dom_rust_types", "verify_todo", "verify_records", "verify_browser"]
        commands = []
        with ExitStack() as stack:
            for name in helpers:
                stack.enter_context(patch.object(verify, name, side_effect=lambda *a, name=name: events.append(name)))
            stack.enter_context(patch.object(verify.TIMINGS, "run", side_effect=lambda command, **kw: commands.append(command)))
            stack.enter_context(patch.object(verify.shutil, "copyfile"))
            stack.enter_context(patch.object(verify, "emit_fixture", return_value=Path("fixture.mjs")))
            stack.enter_context(patch.object(verify, "extract_fixture", return_value=Path("fixture.llbc")))
            refusal = stack.enter_context(patch.object(verify, "verify_rejection"))
            with redirect_stdout(io.StringIO()):
                verify.verify_all(argparse.Namespace(aeneas_dir=Path("/bundle"), chrome="chrome", chrome_no_sandbox=False))
        self.assertEqual(events, helpers)
        self.assertEqual([c[4] for c in commands[:4]], list(validate.CRATES.values()))
        self.assertEqual(commands[4][:2], ["bash", "tools/build.sh"])
        self.assertEqual([c.args[0] for c in refusal.call_args_list], ["unsupported", "unsupported_match", "owned_drop"])
        for script in ("tools/scalars.mjs", "tools/dom_boundary.mjs", "tools/todo_size.py", "tools/compare.mjs", "tools/checked_add.mjs"):
            self.assertTrue(any(script in c for c in commands), script)
        self.assertEqual(sum("--example" in c for c in commands), 3)

    def test_full_gate_failure_writes_timing_and_propagates(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            argv = ["verify.py", "--aeneas-dir", "/bundle", "--chrome", "chrome", "--timings-json", str(report)]
            with patch.object(sys, "argv", argv), patch.object(verify, "verify_all", side_effect=RuntimeError("stop")):
                with redirect_stdout(io.StringIO()), self.assertRaisesRegex(RuntimeError, "stop"):
                    verify.main()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")


class DownloadTests(unittest.TestCase):
    def test_cold_warm_corrupt_and_bad_remote(self):
        # Exercise the actual setup function with a local curl stand-in, no network.
        script = (validate.ROOT / "tools/setup_ci.sh").read_text()
        function = script[script.index("download() {"):script.index("\ndownload \\")]
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            source, cached, log = folder / "source", folder / "cached", folder / "calls"
            source.write_bytes(b"pinned archive")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            shell = '''set -euo pipefail
curl() { printf 'fetch\\n' >> "$CALLS"; cp "$SOURCE" "${@: -1}"; }
''' + function + '\ndownload unused "$DIGEST" "$CACHED"\n'
            if sys.platform == "darwin":
                # setup_ci is Linux-only; macOS's BSD checksum utility lacks --strict.
                shell = "sha256sum() { shasum -a 256 -c; }\n" + shell
            env = dict(os.environ, SOURCE=str(source), CACHED=str(cached), CALLS=str(log), DIGEST=digest)
            def run():
                return subprocess.run(["bash", "-c", shell], env=env, capture_output=True, text=True)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(log.read_text().splitlines(), ["fetch"])
            cached.write_bytes(b"corrupted cache")
            self.assertEqual(run().returncode, 0)
            self.assertEqual(cached.read_bytes(), source.read_bytes())
            self.assertEqual(len(log.read_text().splitlines()), 2)
            cached.unlink()
            source.write_bytes(b"wrong remote bytes")
            self.assertNotEqual(run().returncode, 0)
            self.assertFalse(cached.exists())


if __name__ == "__main__":
    unittest.main()
