"""Light tests of PR28's actual negative helpers; no compiler/Lean job runs."""
import ast
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main
from test_validation import require_rejection
from validation_timing import Timings


def helpers(run):
    source = Path(__file__).with_name("verify_compilation_unit.py").read_text()
    functions = [node for node in ast.parse(source).body
                 if isinstance(node, ast.FunctionDef)
                 and node.name in {"kernel_refuses", "exporter_refuses"}]
    namespace = {"subprocess": SimpleNamespace(run=run), "require_rejection": require_rejection, "TIMINGS": Timings()}
    exec(compile(ast.Module(body=functions, type_ignores=[]), "actual PR28 helpers", "exec"), namespace)
    return namespace


class Pr28Rejections(TestCase):
    def test_recorded_exporter_controls_pass_only_in_explicit_admission_mode(self):
        records = json.loads(Path(__file__).with_name("fixtures").joinpath("pr28-exporter-refusals.json").read_text())["cases"]
        reasons = [{"kind": "unsupported-functional-effect"}, {"kind": "unsupported-u64"},
                   {"kind": "unknown-constant", "declaration": "Fixture.missing"}]
        for record, reason in zip(records, reasons):
            result = record["result"]
            completed = CompletedProcess([], result["status"], result["stdout"], result["stderr"])
            with self.subTest(name=record["name"]), TemporaryDirectory() as directory:
                temp = Path(directory)
                control = helpers(lambda *args, **kwargs: completed)
                control["exporter_refuses"]([], temp / "unit.json", temp / "artifact.lean", reason, record["name"])
                with self.assertRaises(AssertionError):
                    control["kernel_refuses"]([], record["name"])

    def test_stale_or_produced_json_and_certificate_each_refuse(self):
        stderr = "uncaught exception: unsupported scalar signature: Aeneas.Std.U64\n"
        for filename in ["unit.json", "artifact.lean"]:
            for stale in [False, True]:
                with self.subTest(filename=filename, stale=stale), TemporaryDirectory() as directory:
                    temp = Path(directory)
                    calls = []
                    if stale:
                        (temp / filename).write_text("stale")

                    def run(*args, **kwargs):
                        calls.append(args)
                        (temp / filename).write_text("unexpected output")
                        return CompletedProcess([], 1, "", stderr)

                    with self.assertRaises(AssertionError):
                        helpers(run)["exporter_refuses"]([], temp / "unit.json", temp / "artifact.lean",
                                                         {"kind": "unsupported-u64"}, "outputs")
                    self.assertEqual(len(calls), 0 if stale else 1)

    def test_abnormal_process_or_fatal_stdout_does_not_pass_exporter_control(self):
        stderr = "uncaught exception: unsupported scalar signature: Aeneas.Std.U64\n"
        for code, stdout in [(2, ""), (-9, ""), (137, ""), (1, "out of memory")]:
            with self.subTest(code=code, stdout=stdout), TemporaryDirectory() as directory:
                temp = Path(directory)
                result = CompletedProcess([], code, stdout, stderr)
                with self.assertRaises(AssertionError):
                    helpers(lambda *args, **kwargs: result)["exporter_refuses"](
                        [], temp / "unit.json", temp / "artifact.lean", {"kind": "unsupported-u64"}, "abnormal")

    def test_kernel_requires_the_false_claims_equality_evidence(self):
        for output, passes in [("x.lean:1:0: error: Tactic `rfl` failed", True),
                               ("x.lean:1:0: error: Type mismatch", True),
                               ("x.lean:1:0: error: unexpected token", False)]:
            control = helpers(lambda *args, **kwargs: CompletedProcess([], 1, output, ""))
            if passes:
                control["kernel_refuses"]([], "kernel")
            else:
                with self.assertRaises(AssertionError):
                    control["kernel_refuses"]([], "kernel")


if __name__ == "__main__":
    main()
