"""Light harness integration controls; no compiler or Lean execution."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch
import verify


class RecordRefusals(TestCase):
    def control(self, status=1, stdout="", stderr="intended record refusal", artifact=None, stale=False):
        with TemporaryDirectory() as directory:
            temp = Path(directory)
            if stale:
                (temp / "sample.d.mts").write_text("stale")
            calls = []

            def run(command, **kwargs):
                calls.append(command)
                if artifact:
                    (temp / ("sample" + artifact)).write_text("unexpected")
                return CompletedProcess(command, status, stdout, stderr)

            with patch.object(verify, "subprocess", SimpleNamespace(run=run)), \
                    patch.object(verify, "extract_fixture", return_value=temp / "sample.llbc"), \
                    redirect_stdout(StringIO()):
                try:
                    verify.verify_record_refusal("sample", "intended record refusal", "synthetic source", Path("bundle"), {}, temp)
                finally:
                    if stale:
                        self.assertEqual(calls, [])

    def test_current_scalar_diagnostics_are_normal_and_leave_both_outputs_absent(self):
        receipt = json.loads(Path(__file__).with_name("fixtures").joinpath("pr37-41-scalar-refusals.json").read_text())
        self.assertEqual(len(receipt["cases"]), 8)
        expected = {"unknown-statement": "unknown variant `UnknownCoreStatement`",
                    "malformed-call": "missing field `call`", "dead-loop": "statement after LLBC return",
                    "uninitialized-fake-read": "uninitialized record/scalar local",
                    "missing-root": "scalar Core root must resolve uniquely",
                    "reference-root": "update_mut: unknown LLBC record identity",
                    "dead-call-after-return": "statement after LLBC return",
                    "dead-cps-call-arity": "LLBC call argument arity mismatch"}
        self.assertEqual({row["name"] for row in receipt["cases"]}, set(expected))
        for row in receipt["cases"]:
            result = row["result"]
            self.assertIsNone(result["signal"])
            verify.require_rejection(CompletedProcess([], result["status"], result["stdout"], result["stderr"]),
                                     row["name"], diagnostic=expected[row["name"]])
            self.assertFalse(row["jsExists"])
            self.assertFalse(row["typesExists"])
        self.assertEqual(len(receipt["positiveControls"]), 1)
        self.assertEqual(receipt["positiveControls"][0]["result"]["status"], 0)

    def test_normal_refusal(self):
        self.control()

    def test_abnormal_exit_never_counts(self):
        for code in [0, 2, 124, 125, 137, -9]:
            with self.subTest(code=code), self.assertRaises((SystemExit, AssertionError)):
                self.control(status=code)

    def test_resources_and_wrong_stream_never_count(self):
        for kwargs in [dict(stdout="out of memory"), dict(stderr="intended record refusal\nmaximum number of heartbeats"), dict(stdout="intended record refusal", stderr="other error")]:
            with self.subTest(kwargs=kwargs), self.assertRaises((SystemExit, AssertionError)):
                self.control(**kwargs)

    def test_both_outputs_and_stale_declaration_refuse(self):
        for artifact in [".mjs", ".d.mts"]:
            with self.subTest(artifact=artifact), self.assertRaises(SystemExit):
                self.control(artifact=artifact)
        with self.assertRaises(SystemExit):
            self.control(stale=True)


if __name__ == "__main__":
    main()
