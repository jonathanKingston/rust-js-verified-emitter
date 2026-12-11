"""Regressions for the actual 29/31/33 negative helpers; no heavy job runs."""
import ast
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main
from test_validation import require_rejection
from validation_timing import Timings


def helper(run):
    source = Path(__file__).with_name("verify_compilation_unit.py").read_text()
    functions = [node for node in ast.parse(source).body
                 if isinstance(node, ast.FunctionDef) and node.name == "compiler_refuses"]
    namespace = {"subprocess": SimpleNamespace(run=run), "require_rejection": require_rejection, "TIMINGS": Timings()}
    exec(compile(ast.Module(body=functions, type_ignores=[]), "actual batch helper", "exec"), namespace)
    return namespace["compiler_refuses"]


class BatchRejections(TestCase):
    def test_exact_refusal_and_both_output_absences(self):
        for prefix in ["scalar unit refused:", "LLBC emission failed:"]:
            with self.subTest(prefix=prefix), TemporaryDirectory() as directory:
                output = Path(directory) / "result.mjs"
                helper(lambda *a, **kw: CompletedProcess([], 1, "", prefix + " unit parameter"))(
                    [], output, "unit parameter", diagnostic=prefix)

    def test_recorded_actual_cli_diagnostics_pass_the_shared_guard(self):
        records = json.loads(Path(__file__).with_name("fixtures").joinpath("pr33-compiler-refusals.json").read_text())["cases"]
        expected = ["scalar unit refused: UnsupportedSignature",
                    "LLBC emission failed: unit_argument: public inputs must be u32, i32, f64 or bool",
                    "scalar unit refused: scalar Core supports only u32/bool/unit",
                    "scalar-core-check supports only u32/bool results; Unit result refused"]
        for record, diagnostic in zip(records, expected):
            result = record["result"]
            completed = CompletedProcess([], result["status"], result["stdout"], result["stderr"])
            require_rejection(completed, record["name"], diagnostic=diagnostic)
            self.assertEqual(result["stdout"], "")
            if "jsExists" in record:
                self.assertFalse(record["jsExists"])
                self.assertFalse(record["typesExists"])

    def test_each_stale_or_produced_output_fails(self):
        for extension in [".mjs", ".d.mts"]:
            for stale in [False, True]:
                with self.subTest(extension=extension, stale=stale), TemporaryDirectory() as directory:
                    output = Path(directory) / "result.mjs"
                    path = output.with_suffix(extension)
                    calls = []
                    if stale:
                        path.write_text("stale")
                    def run(*a, **kw):
                        calls.append(True)
                        path.write_text("unexpected")
                        return CompletedProcess([], 1, "", "scalar unit refused: unit parameter")
                    with self.assertRaises(AssertionError):
                        helper(run)([], output, "outputs", diagnostic="scalar unit refused:")
                    self.assertEqual(len(calls), 0 if stale else 1)

    def test_process_failure_or_fatal_either_stream_cannot_pass(self):
        for code, stdout, stderr in [(2, "", ""), (-9, "", ""), (137, "", ""),
                                     (1, "out of memory", ""), (1, "", "uncaught exception")]:
            with self.subTest(code=code, stdout=stdout, stderr=stderr), TemporaryDirectory() as directory:
                result = CompletedProcess([], code, stdout, "scalar unit refused: " + stderr)
                with self.assertRaises(AssertionError):
                    helper(lambda *a, **kw: result)([], Path(directory) / "result.mjs", "failure", diagnostic="scalar unit refused:")


if __name__ == "__main__":
    main()
