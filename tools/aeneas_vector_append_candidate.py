"""Create a test-only Aeneas runtime checkout with the existing append candidate.

The two shared source files in the real checkout are never written by this tool.
Run Cargo in the printed directory to exercise the normal Aeneas compiler entry.
"""
from pathlib import Path
import json
import re
import subprocess
import tempfile

CANDIDATE = "8ff84d271e136c8c001b649dacaad792f6d50953"
CORE = "crates/core-ir/src/lib.rs"
BACKEND = "crates/backend-js/src/lib.rs"
FRONTEND = "emitter/src/aeneas_core.rs"
ROOT = Path(__file__).resolve().parent.parent


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args], text=True)


def one(source, pattern):
    matches = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"expected unique candidate snippet: {pattern}")
    return matches[0]


def insert(source, anchor, snippet, *, after=False):
    if source.count(anchor) != 1:
        raise ValueError(f"expected unique overlay insertion point: {anchor}")
    return source.replace(anchor, anchor + snippet if after else snippet + anchor)


def overlay_core(tree):
    candidate = git("show", f"{CANDIDATE}:{CORE}")
    path = tree / CORE
    base = path.read_text()
    cap = one(candidate, r"^/// Maximum length of an owned vector produced by shared append\.\n"
              r"pub const VECTOR_APPEND_MAX_LENGTH: u32 = u32::MAX;\n\n")
    append = one(candidate, r"^    /// Allocate an ordered vector value with one element appended\..*?"
                 r"^    VectorAppend \{\n.*?^    \},\n")
    expect_vector = one(candidate, r"^    ExpectedVector\(ValueId\),\n")
    rules = re.findall(r"^        Operation::VectorAppend \{ vector, value \} => \{\n.*?^        \}\n",
                       candidate, re.MULTILINE | re.DOTALL)
    if len(rules) != 2:
        raise ValueError("expected candidate validation and execution rules")
    base = insert(base, "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub enum Type", cap)
    base = insert(base, "    VectorEmpty(VectorElement),\n", append, after=True)
    base = insert(base, "    ExpectedEnum(ValueId),\n", expect_vector, after=True)
    # The validator and evaluator have the same next arm. Place each rule
    # after its unique existing anchor instead of relying on arm order.
    vector_type = re.search(r"^        Operation::VectorEmpty\(element\) => \{\n.*?^        \}\n",
                            base, re.MULTILINE | re.DOTALL)
    if vector_type is None:
        raise ValueError("missing vector type rule")
    base = insert(base, vector_type[0], rules[0], after=True)
    base = insert(base, "        Operation::VectorEmpty(element) => Value::vector(element, vec![]),\n",
                  rules[1], after=True)
    path.write_text(base)


def overlay_backend(tree):
    candidate = git("show", f"{CANDIDATE}:{BACKEND}")
    path = tree / BACKEND
    base = path.read_text()
    helper = one(candidate, r"^fn vector_append_helper\(.*?^}\n\n")
    used = one(candidate, r"^    let mut vector_append = false;\n")
    admit = one(candidate, r"^                Operation::VectorAppend \{ \.\. \} => vector_append = true,\n")
    symbol = one(candidate, r"^    let vector_append = if vector_append \{\n.*?^    };\n")
    emit = one(candidate, r"^                Operation::VectorAppend \{ vector, value \} => Expr::call\(\n"
                         r".*?^                \),\n")
    base = insert(base, "/// Private scalar kernel for integration into a guarded LLBC module.", helper)
    base = insert(base, "    let mut sub = false;\n", used, after=True)
    base = insert(base, "                Operation::VectorEmpty(element) if accepted(Type::Vector(element)) => {}\n",
                  admit, after=True)
    base = insert(base, "    // Keep the established forward-only output byte stable.", symbol)
    base = insert(base, "                Operation::VectorEmpty(_) => Expr::record(vec![]),\n", emit, after=True)
    path.write_text(base)


def overlay_frontend(tree):
    path = tree / FRONTEND
    base = insert(path.read_text(), '            ("call", [name, arguments]) => {\n', '''
            ("vector_append", [element, vector, value]) => {
                let exit = mode.value()?;
                let element: Element = serde_json::from_value(element.clone())
                    .map_err(|_| "unsupported vector append element type")?;
                let element = element.core();
                let (vector, vector_type) = self.expression(vector, &frame, &mut out)?;
                let (value, value_type) = self.expression(value, &frame, &mut out)?;
                if vector_type != c::Type::Vector(element) || value_type != element.ty() {
                    return Err("functional vector append type mismatch".into());
                }
                let result = self.push(&mut out, c::Operation::VectorAppend { vector, value });
                self.finish_value(index, result, &frame, exit)
            }
''')
    base = insert(base, '            (\"ret\" | \"done\" | \"str_is_empty\" | \"string_from_str\" | \"str_trim\", [_])',
                  '            (\"vector_append\", [_, _, _]) => {}\n')
    path.write_text(base)


def main():
    base = git("rev-parse", "HEAD").strip()
    directory = Path(tempfile.mkdtemp(prefix="aeneas-vector-append-runtime-"))
    with subprocess.Popen(["git", "-C", ROOT, "archive", base], stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "-xf", "-", "-C", directory], stdin=archive.stdout, check=True)
        if archive.wait() != 0:
            raise RuntimeError("git archive failed")
    overlay_core(directory)
    overlay_backend(directory)
    overlay_frontend(directory)
    (directory / "vector-append-candidate.json").write_text(json.dumps(
        {"aeneasSource": base, "candidate": CANDIDATE, "scope": "test-only overlay"}, indent=2) + "\n")
    print(directory)


if __name__ == "__main__":
    main()
