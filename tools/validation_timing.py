"""Wall-clock diagnostics only: timing records never substitute for a check."""
from contextlib import contextmanager
from functools import wraps
import json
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
            self.records.append({"name": name, "seconds": elapsed, "status": status})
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
