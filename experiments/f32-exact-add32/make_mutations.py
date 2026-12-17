"""Generate strict textual regression controls; never execute emitter output."""
from pathlib import Path

SOURCE = Path("exact-add32.mjs")
VARIANTS = (
    ("unrounded", "Math.fround(v3 + v4)", "v3 + v4"),
    ("wrong-guard", "!Object.is(value, Math.fround(value))", "false"),
    ("duplicate-guard", "$guard_f32(v2);", "$guard_f32(v1);"),
    ("operand", "v4 = v2;", "v4 = v1;"),
    ("reference", "return v0;", "return v3;"),
    ("shadow", "function $guard_f32(value) {",
     "const Math = {fround(x) { return x; }};\nfunction $guard_f32(value) {"),
    ("asi-return", "return v0;", "return\nv0;"),
)

def main():
    text = SOURCE.read_bytes().decode("utf-8", errors="strict")
    for name, before, after in VARIANTS:
        if text.count(before) != 1:
            raise SystemExit(f"unexpected source for mutation {name}")
        with Path(f"{name}.mjs").open("xb") as result:
            result.write(text.replace(before, after, 1).encode("utf-8"))

if __name__ == "__main__":
    main()
