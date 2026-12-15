"""Choose which proof areas a pull request needs instead of the full gate.

See CI.md, "Proof areas". The pinned full gate (tools/verify.py) checks every
proof in one ~2-hour pipeline. A proof area is a group of proofs and their
checkers that can be built and checked on its own in minutes. A pull request
whose every non-documentation change belongs to proof areas runs only those
areas; anything else (the emitter, crates, build scripts, CI itself, any file
no area claims) still runs the full gate. Pushes to main always run the full
gate, so an area that misses something is caught on main.

A file belongs to an area only if:
- the area lists it in AREAS below;
- for a Lean file, every proof that imports it (directly or not) is also in
  the area, so the area rechecks everything a change can break;
- no other non-documentation file mentions it, except the area's own files,
  its script and the mentions listed in `comments` (checked by
  tools/test_validation_tooling.py, so a new consumer elsewhere fails CI
  until it is added to the area or the file leaves it).

Usage: python3 tools/ci_areas.py PATH...      (paths changed by the PR)
Prints `full=true|false` and `areas=<JSON list>`.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Each area: the files it owns, the script that checks them
# (`<script> standalone` in CI, `<script> check <dir>` from tools/build.sh), and
# files that may mention its files in comments only.
AREAS = {
    "browser-proofs": {
        "script": "tools/proof_areas/browser-proofs.sh",
        "files": [
            "proof/BrowserRuntime.lean",
            "proof/BrowserRuntimeSound.lean",
            "proof/BrowserGuardsSound.lean",
            "proof/BrowserStorage.lean",
            "tools/browser_runtime_diff.mjs",
            "tools/test_browser_runtime_mutants.py",
            "tools/browser_guards_diff.mjs",
            "tools/test_browser_guards_mutants.py",
            "tools/browser_storage_diff.mjs",
        ],
        "comments": [
            "proof/BrowserBoundary.lean",
            "proof/BrowserGuards.lean",
            "proof/BrowserJson.lean",
        ],
    },
}

# Folders whose Lean files can import proof modules.
LEAN_DIRS = ("proof", "proof/generated", "tools/fixtures")


def is_docs(path):
    """Mirror of is_docs in tools/ci_classify.sh."""
    if path.startswith("crates/"):
        return False
    return path.endswith((".md", ".png", ".jpg", ".svg"))


def lean_importers(root=ROOT):
    """Map each proof module name to the Lean files (repo paths) importing it."""
    importers = {}
    for folder in LEAN_DIRS:
        for lean in sorted((root / folder).glob("*.lean")):
            text = lean.read_text(encoding="utf-8")
            for module in re.findall(r"^import\s+(\S+)", text, re.M):
                importers.setdefault(module, set()).add(lean.relative_to(root).as_posix())
    return importers


def dependents(path, importers):
    """Every Lean file that imports `path`, transitively."""
    seen, todo = set(), [Path(path).stem]
    while todo:
        for user in importers.get(todo.pop(), ()):
            if user not in seen:
                seen.add(user)
                todo.append(Path(user).stem)
    return seen


def area_of(path, importers, areas=AREAS):
    """The area owning `path`, or None if only the full gate covers it."""
    for name, area in areas.items():
        owned = set(area["files"]) | {area["script"]}
        if path not in owned:
            continue
        if path.endswith(".lean") and not dependents(path, importers) <= owned:
            return None
        return name
    return None


def select(paths, root=ROOT, areas=AREAS):
    """Return (full, sorted area names) for the changed `paths`."""
    importers = lean_importers(root)
    chosen = set()
    for path in paths:
        if is_docs(path):
            continue
        name = area_of(path, importers, areas)
        if name is None:
            print(f"Full gate required for: {path}", file=sys.stderr)
            return True, []
        chosen.add(name)
    return False, sorted(chosen)


def main(argv):
    full, areas = select(argv)
    if not full:
        print(f"Proof areas only: {', '.join(areas) or 'none'}", file=sys.stderr)
    print(f"full={'true' if full else 'false'}")
    print(f"areas={json.dumps(areas, separators=(',', ':'))}")


if __name__ == "__main__":
    main(sys.argv[1:])
