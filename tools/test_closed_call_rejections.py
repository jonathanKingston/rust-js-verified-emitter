"""Exercise the actual call-certificate mutation sentinels without Lean jobs."""
import ast
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from textwrap import dedent
from types import SimpleNamespace
from unittest import TestCase, main
from test_validation import require_rejection

SOURCE = Path(__file__).with_name("verify_compilation_unit.py").read_text()


def changed_certificate(original):
    start = SOURCE.index("    original_certificate_bytes = certificate.read_bytes()")
    end = SOURCE.index("    # Independently reject changed bytes", start)
    namespace = {"original_certificate": original,
                 "certificate": SimpleNamespace(read_bytes=lambda: original.encode())}
    exec(compile(ast.parse(dedent(SOURCE[start:end])), "actual call mutation preconditions", "exec"), namespace)
    return namespace


def scalar_helper(run):
    source = Path(__file__).with_name("verify_scalar_core.py").read_text()
    functions = [node for node in ast.parse(source).body
                 if isinstance(node, ast.FunctionDef) and node.name == "compiler_refuses"]
    namespace = {"subprocess": SimpleNamespace(run=run), "require_rejection": require_rejection}
    exec(compile(ast.Module(body=functions, type_ignores=[]), "actual scalar refusal helper", "exec"), namespace)
    return namespace["compiler_refuses"]


class CallMutationSentinels(TestCase):
    def test_unique_actual_call_argument_pattern_changes(self):
        original = "prefix [(.param 1),(.param 0)] suffix"
        changed = changed_certificate(original)
        self.assertEqual(changed["changed_certificate"], "prefix [(.param 0),(.param 1)] suffix")
        self.assertEqual(changed["original_certificate_bytes"], original.encode())

    def test_missing_and_ambiguous_patterns_fail_before_proof_checks(self):
        for original in ["missing", "[(.param 1),(.param 0)] [(.param 1),(.param 0)]"]:
            with self.subTest(original=original), self.assertRaises(AssertionError):
                changed_certificate(original)

    def test_actual_written_bytes_check_rejects_noop_write(self):
        original = "[(.param 1),(.param 0)]"
        namespace = changed_certificate(original)
        namespace["certificate"] = SimpleNamespace(write_text=lambda _: None, read_bytes=lambda: original.encode())
        start = SOURCE.index("    certificate.write_text(changed_certificate)")
        end = SOURCE.index("    kernel_refuses", start)
        with self.assertRaises(AssertionError):
            exec(compile(ast.parse(dedent(SOURCE[start:end])), "actual call mutation write sentinel", "exec"), namespace)


class ClosedCallRefusals(TestCase):
    def test_current_record_compiler_has_the_captured_panic_refusal(self):
        record = json.loads(Path(__file__).with_name("fixtures").joinpath("pr37-41-panic-format-refusal.json").read_text())
        result = record["result"]
        require_rejection(CompletedProcess([], result["status"], result["stdout"], result["stderr"]),
                          "current explicit panic formatting", diagnostic="scalar unit refused: scalar Core refuses statement/effect")
        self.assertIsNone(result["signal"])
        self.assertFalse(record["jsExists"])
        self.assertFalse(record["typesExists"])

    def test_recorded_scalar_controls_have_intended_normal_diagnostics(self):
        record = json.loads(Path(__file__).with_name("fixtures").joinpath("pr35-scalar-refusals.json").read_text())
        self.assertEqual(len(record["cases"]), 8)
        expected = {
            "unknown-statement": "unknown variant `UnknownCoreStatement`",
            "malformed-call": "missing field `call`",
            "dead-loop": "statement after LLBC return",
            "uninitialized-fake-read": "uninitialized scalar fake read",
            "missing-root": "scalar Core root must resolve uniquely",
            "reference-root": "update_mut: scalar Core supports only u32/bool/unit",
            "dead-call-after-return": "statement after LLBC return",
            "dead-cps-call-arity": "LLBC call argument arity mismatch",
        }
        self.assertEqual({case["name"] for case in record["cases"]}, set(expected))
        for case in record["cases"]:
            result = case["result"]
            completed = CompletedProcess([], result["status"], result["stdout"], result["stderr"])
            require_rejection(completed, case["name"], diagnostic=expected[case["name"]])
            self.assertFalse(case["jsExists"])
            self.assertFalse(case["typesExists"])
        self.assertEqual(len(record["positiveControls"]), 1)
        self.assertEqual(record["positiveControls"][0]["result"]["status"], 0)

    def test_scalar_helper_checks_each_output_before_and_after(self):
        for extension in [".mjs", ".d.mts"]:
            for stale in [False, True]:
                with self.subTest(extension=extension, stale=stale), TemporaryDirectory() as directory:
                    output = Path(directory) / "result.mjs"
                    path = output.with_suffix(extension)
                    calls = []
                    if stale:
                        path.write_text("stale")
                    def run(*a, **kw):
                        self.assertTrue(kw["text"])
                        self.assertTrue(kw["capture_output"])
                        calls.append(True)
                        path.write_text("unexpected")
                        return CompletedProcess([], 1, "", "LLBC emission failed: expected restriction")
                    with self.assertRaises(AssertionError):
                        scalar_helper(run)(Path(directory), [], output, "expected restriction", "outputs")
                    self.assertEqual(len(calls), 0 if stale else 1)

    def test_scalar_helper_accepts_only_normal_refusal(self):
        for code, stdout in [(1, ""), (2, ""), (124, ""), (125, ""), (137, ""), (-9, ""), (1, "out-of-memory")]:
            with self.subTest(code=code, stdout=stdout), TemporaryDirectory() as directory:
                result = CompletedProcess([], code, stdout, "LLBC emission failed: expected restriction")
                invoke = lambda: scalar_helper(lambda *a, **kw: result)(
                    Path(directory), [], Path(directory) / "result.mjs", "expected restriction", "process")
                if code == 1 and not stdout:
                    invoke()
                else:
                    with self.assertRaises(AssertionError):
                        invoke()

    def test_fresh_panic_formatting_refusal_and_original_failure_diagnostics(self):
        captured = json.loads(Path(__file__).with_name("fixtures").joinpath("pr36-panic-format-refusal.json").read_text())
        result = captured["result"]
        completed = CompletedProcess([], result["status"], result["stdout"], result["stderr"])
        diagnostic = "scalar unit refused: scalar Core refuses statement/effect"
        self.assertIn('"panic formatting temporaries", diagnostic="' + diagnostic + '"', SOURCE)
        require_rejection(completed, "panic formatting", diagnostic=diagnostic)
        self.assertFalse(captured["jsExists"])
        self.assertFalse(captured["typesExists"])
        with self.assertRaises(AssertionError) as failure:
            require_rejection(completed, "wrong diagnostic", diagnostic="old unrelated diagnostic")
        self.assertIn("original exit=1", str(failure.exception))
        self.assertIn(result["stderr"], str(failure.exception))

    def test_recorded_foreign_owner_is_admission_and_never_a_kernel_false_claim(self):
        record = json.loads(Path(__file__).with_name("fixtures").joinpath("pr36-foreign-callee-refusal.json").read_text())
        result = record["result"]
        completed = CompletedProcess([], result["status"], result["stdout"], result["stderr"])
        require_rejection(completed, "foreign callee", mode="aeneas-exporter-admission",
                          reason={"kind": "foreign-source-callee", "declaration": "SharedCalls.subtract"})
        with self.assertRaises(AssertionError):
            require_rejection(completed, "foreign callee", mode="kernel-false-claim")
        self.assertFalse(record["jsonExists"])
        self.assertFalse(record["certificateExists"])


if __name__ == "__main__":
    main()
