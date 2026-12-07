"""Measure startup JavaScript with one gzip stream per served file."""
from pathlib import Path
import gzip

ROOT = Path(__file__).resolve().parents[1] / "dist"


def size(files):
    scripts = [(ROOT / file).read_bytes() for file in files]
    return sum(map(len, scripts)), sum(len(gzip.compress(s, mtime=0)) for s in scripts)


if __name__ == "__main__":
    modular = size(("todo-entry.mjs", "todo-dom.mjs", "dom-checked.mjs", "scalar.mjs"))
    bundled = size(("todo-app.mjs",))
    print(f"TodoMVC separate modules: {modular[0]} bytes raw, {modular[1]} bytes gzipped")
    print(f"TodoMVC browser bundle: {bundled[0]} bytes raw, {bundled[1]} bytes gzipped")
    if bundled[1] >= modular[1]:
        raise SystemExit("Bundling did not reduce the TodoMVC gzip payload")
