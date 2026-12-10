"""Light diagnostic tests through real strict Node guards; no Lean/Rust job."""
import ast
import copy
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
from subprocess import CompletedProcess, TimeoutExpired
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch

from test_validation import require_rejection
from validation_timing import Timings

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "tools/verify_compilation_unit.py"
NAMES = ("kernel_refuses", "exporter_refuses", "compiler_refuses")


def helpers(timing, process, guard=require_rejection):
    # Do not import the executable extraction driver or run its top-level work.
    nodes = [node for node in ast.parse(DRIVER.read_text()).body
             if isinstance(node, ast.FunctionDef) and node.name in NAMES]
    namespace = {"TIMINGS": timing, "subprocess": SimpleNamespace(run=process),
                 "require_rejection": guard, "Path": Path}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(DRIVER), "exec"), namespace)
    return namespace


class RefusalTimings(TestCase):
    def invoke(self, kind, result=None, *, raises=None, stale=None, created=None,
               expected="passed", guard=None):
        with TemporaryDirectory() as folder:
            folder = Path(folder)
            profile = folder / "profile.jsonl"
            output, certificate = folder / "out.mjs", folder / "Out.lean"
            declaration = output.with_suffix(".d.mts")
            paths = {"output": output, "certificate": certificate, "declaration": declaration}
            for name in stale or []:
                paths[name].write_text("sentinel")
            timing, calls = Timings(), []
            args = ["dummy-executable", "literal $(not-a-shell)"]
            env = {"LITERAL": "$unchanged"}

            def process(command, **kwargs):
                self.assertIs(command, args)
                self.assertEqual(kwargs, {"capture_output": True, "text": True, "env": env})
                self.assertEqual(timing.records, [])
                calls.append(command)
                if raises is not None:
                    raise raises
                for name in created or []:
                    paths[name].write_text("unexpected output")
                return result

            def actual_guard(*a, **kw):
                self.assertEqual(timing.records, [])
                checked = require_rejection(*a, **kw)
                self.assertEqual(timing.records, [])
                return checked

            scope = helpers(timing, process, guard or actual_guard)
            if kind == "kernel":
                call = lambda: scope["kernel_refuses"](args, "sample", env)
            elif kind == "exporter":
                call = lambda: scope["exporter_refuses"](args, output, certificate,
                    {"kind": "unsupported-matcher-shape"}, "sample", env)
            else:
                call = lambda: scope["compiler_refuses"](args, output, "sample", "expected compiler refusal", env)
            with patch.dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile)), redirect_stdout(StringIO()):
                if expected == "passed":
                    call()
                else:
                    error = type(raises) if raises is not None else AssertionError
                    with self.assertRaises(error):
                        call()
            self.assertEqual(len(timing.records), 1)
            record = timing.records[0]
            self.assertEqual(record["status"], expected)
            self.assertEqual(record["name"], f"expected {kind} refusal: sample")
            self.assertGreaterEqual(record["seconds"], 0)
            rows = [json.loads(line) for line in profile.read_text().splitlines()]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["status"], expected)
            if stale:
                self.assertEqual(calls, [])
                for name in stale:
                    self.assertEqual(paths[name].read_text(), "sentinel")
            return record

    @staticmethod
    def result(kind, code=1, stdout=None, stderr=None):
        defaults = {"kernel": ("fixture.lean:1:0: error: Tactic `rfl` failed\n", ""),
                    "exporter": ("", "uncaught exception: unsupported scalar matcher shape\n"),
                    "compiler": ("", "expected compiler refusal\n")}
        a, b = defaults[kind]
        return CompletedProcess([], code, a if stdout is None else stdout, b if stderr is None else stderr)

    def test_detimed_helper_asts_equal_exact83_originals(self):
        fixture = json.loads((ROOT / "tools/fixtures/refusal-timing-original-helpers.json").read_text())
        self.assertEqual(fixture["sourceRevision"], "8bae31927f3bbd13e7b071585ce69f57ce232641")
        tree = ast.parse(DRIVER.read_text())
        for name in NAMES:
            node = copy.deepcopy(next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name))
            self.assertEqual(len(node.body), 1)
            self.assertIsInstance(node.body[0], ast.With)
            context = node.body[0].items[0].context_expr
            self.assertEqual(ast.dump(context.func), ast.dump(ast.parse("TIMINGS.stage", mode="eval").body))
            node.body = node.body[0].body
            original = ast.parse(fixture["helpers"][name]).body[0]
            self.assertEqual(ast.dump(node), ast.dump(original), name)

    def test_passed_only_after_actual_intended_strict_guard(self):
        for kind in ("kernel", "exporter", "compiler"):
            with self.subTest(kind=kind):
                self.invoke(kind, self.result(kind))

    def test_wrong_process_status_and_signal_are_failed_diagnostics(self):
        for kind in ("kernel", "exporter", "compiler"):
            for code in (0, 2, 124, 125, -9):
                with self.subTest(kind=kind, code=code):
                    self.invoke(kind, self.result(kind, code), expected="failed")

    def test_resources_in_either_stream_fail_through_real_guards(self):
        for kind in ("kernel", "exporter", "compiler"):
            good = self.result(kind)
            for text in ("out-of-memory", "maximum number of heartbeats", "stack overflow", "uncaught exception: unrelated"):
                for stream in ("stdout", "stderr"):
                    with self.subTest(kind=kind, text=text, stream=stream):
                        values = {"stdout": good.stdout, "stderr": good.stderr}
                        values[stream] += text
                        self.invoke(kind, self.result(kind, **values), expected="failed")

    def test_unintended_rejection_is_failed(self):
        for kind in ("kernel", "exporter", "compiler"):
            self.invoke(kind, self.result(kind, stdout="", stderr="different diagnostic"), expected="failed")

    def test_preexisting_outputs_fail_before_process_and_keep_sentinels(self):
        for kind, pairs in (("exporter", (("output",), ("certificate",), ("output", "certificate"))),
                            ("compiler", (("output",), ("declaration",), ("output", "declaration")))):
            for stale in pairs:
                with self.subTest(kind=kind, stale=stale):
                    self.invoke(kind, self.result(kind), stale=stale, expected="failed")

    def test_post_refusal_outputs_fail_even_after_strict_guard_succeeds(self):
        for kind, names in (("exporter", ("output", "certificate")), ("compiler", ("output", "declaration"))):
            for name in names:
                with self.subTest(kind=kind, created=name):
                    self.invoke(kind, self.result(kind), created=(name,), expected="failed")

    def test_spawn_timeout_and_interrupt_exceptions_propagate_as_failed(self):
        for kind in ("kernel", "exporter", "compiler"):
            for error in (FileNotFoundError("missing executable"), TimeoutExpired("dummy", 1), KeyboardInterrupt()):
                with self.subTest(kind=kind, error=type(error).__name__):
                    self.invoke(kind, raises=error, expected="failed")


if __name__ == "__main__":
    main()
