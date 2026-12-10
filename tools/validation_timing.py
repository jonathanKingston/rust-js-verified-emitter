"""Wall-clock diagnostics only: timing records never substitute for a check."""
from contextlib import contextmanager
from functools import wraps
import json
import os
import sys
from pathlib import Path
import subprocess
import time


class Timings:
    def __init__(self):
        self.records = []

    @contextmanager
    def stage(self, name):
        start = time.monotonic()
        status = "failed"
        print(f"[validation] start {name}", flush=True)
        try:
            yield
            status = "passed"
        finally:
            elapsed = time.monotonic() - start
            record = {"name": name, "seconds": elapsed, "status": status}
            self.records.append(record)
            profile = os.environ.get("VALIDATION_PROFILE_JSONL")
            if profile:
                # Append one complete record per write; no cached success is consumed.
                with Path(profile).open("a") as output:
                    output.write(json.dumps({"schema": 1, "pid": os.getpid(), **record}) + "\n")
            print(f"[validation] {status} {name}: {elapsed:.3f}s", flush=True)

    def run(self, command, **kwargs):
        # Labels are diagnostics, not shell commands. Preserve subprocess semantics.
        with self.stage("command: " + " ".join(str(arg) for arg in command)):
            return subprocess.run(command, **kwargs)

    def write(self, path):
        if path is not None:
            path = Path(path)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps({"schema": 1, "records": self.records}, indent=2) + "\n")


TIMINGS = Timings()


def timed(name):
    def decorate(function):
        @wraps(function)
        def wrapped(*args, **kwargs):
            with TIMINGS.stage(name):
                return function(*args, **kwargs)
        return wrapped
    return decorate


def main(argv=None):
    command = list(sys.argv[1:] if argv is None else argv)
    if command[:1] == ["--"]:
        command.pop(0)
    if not command:
        raise SystemExit("usage: validation_timing.py -- COMMAND [ARG ...]")
    # Inherit streams and preserve failure; this wrapper is never a shell evaluator.
    try:
        result = TIMINGS.run(command, check=True)
    except subprocess.CalledProcessError as error:
        result = error
    if result.returncode < 0:
        # Preserve signal identity for negative-proof harnesses and cancellation.
        import signal
        if -result.returncode not in (signal.SIGKILL, signal.SIGSTOP):
            signal.signal(-result.returncode, signal.SIG_DFL)
        os.kill(os.getpid(), -result.returncode)
    raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
