"""Generate the Rust and Lean/JavaScript snapshot boundary from the app schema."""

import argparse
import json
import re
from pathlib import Path


SOURCE = "Generated from schemas/todo_snapshot.json by tools/gen_todo_snapshot.py."
# Schema primitives use the same wire names as the browser boundary guards.
PRIMITIVES = {
    "u32": ("u32", "U32", "decodeU32"),
    "bool": ("bool", "Bool", "decodeBool"),
    "text": ("String", "String", "decodeText"),
}


def unique_fields(pairs):
    fields = {}
    for name, value in pairs:
        if name in fields:
            raise ValueError(f"duplicate name {name}")
        fields[name] = value
    return fields


def validate_type(ty, known):
    if isinstance(ty, list) and len(ty) == 1:
        validate_type(ty[0], known)
    elif not isinstance(ty, str) or ty not in known:
        raise ValueError(f"expected a primitive, an earlier record, or an array type, got {ty!r}")


def load_schema(path):
    records = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    if not isinstance(records, dict) or "Snapshot" not in records:
        raise ValueError("schema must define a Snapshot record")
    known = set(PRIMITIVES)
    for name, fields in records.items():
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", name):
            raise ValueError(f"invalid record name {name!r}")
        if not isinstance(fields, dict) or not fields:
            raise ValueError(f"{name} must define fields")
        for field, ty in fields.items():
            if not re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z][a-z0-9]*)*", field):
                raise ValueError(f"invalid field name {field!r}")
            validate_type(ty, known)
        known.add(name)
    return records


def rust_type(ty):
    if isinstance(ty, list):
        return f"Vec<{rust_type(ty[0])}>"
    return PRIMITIVES[ty][0] if ty in PRIMITIVES else ty


def lean_type(ty):
    if isinstance(ty, list):
        return f"List ({lean_type(ty[0])})"
    return PRIMITIVES[ty][1] if ty in PRIMITIVES else ty


def lean_decoder(ty):
    if isinstance(ty, list):
        return f"(decodeArray {lean_decoder(ty[0])})"
    return PRIMITIVES[ty][2] if ty in PRIMITIVES else f"decode{ty}"


def lean_field(field):
    first, *rest = field.split("_")
    return first + "".join(word.capitalize() for word in rest)


def contract(ty, records):
    if isinstance(ty, list):
        return f"[{contract(ty[0], records)}]"
    if ty in PRIMITIVES:
        return ty
    fields = ",".join(f"{field}:{contract(inner, records)}" for field, inner in records[ty].items())
    return "{" + fields + "}"


def guard_checks(ty, value, records, depth=0):
    if isinstance(ty, list):
        suffix = str(depth) if depth else ""
        index, item = f"i{suffix}", f"item{suffix}"
        yield f'checked({value}, Array.isArray({value}), "array");'
        yield f"for (let {index} = 0; {index} < {value}.length; {index}++) {{"
        yield f"  const {item} = {value}[{index}];"
        yield from ("  " + line for line in guard_checks(ty[0], item, records, depth + 1))
        yield "}"
    elif ty in PRIMITIVES:
        yield f"{ty}({value});"
    else:
        fields = records[ty]
        yield f"record({value}, {json.dumps(list(fields))});"
        for name, inner in fields.items():
            yield from guard_checks(inner, f"{value}.{name}", records, depth)


def rust_source(records):
    lines = [f"// {SOURCE}"]
    for name, fields in records.items():
        lines.extend(("", f"pub struct {name} {{"))
        lines.extend(f"    pub {field}: {rust_type(ty)}," for field, ty in fields.items())
        lines.append("}")
    return "\n".join(lines) + "\n"


def lean_source(records):
    lines = [
        f"-- {SOURCE}",
        "import BrowserWire",
        "",
        "namespace BrowserBoundary",
    ]
    for name, fields in records.items():
        lines.extend(("", f"structure {name} where"))
        lines.extend(f"  {lean_field(field)} : {lean_type(ty)}" for field, ty in fields.items())
        lines.extend(("", f"def decode{name} : Wire → Option {name}", "  | .object fields => do"))
        lines.extend(
            f'      let {lean_field(field)} ← fields.lookup "{field}" >>= {lean_decoder(ty)}'
            for field, ty in fields.items()
        )
        lines.extend(("      return { " + ", ".join(map(lean_field, fields)) + " }", "  | _ => none"))
    lines.extend((
        "",
        f'def snapshotContract := "{contract("Snapshot", records)}"',
        "",
        'def snapshotGuard := r#"function snapshot(value) {',
    ))
    lines.extend("  " + line for line in guard_checks("Snapshot", "value", records))
    lines.extend(("  return value;", "}", '"#', "", "end BrowserBoundary"))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schema", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    records = load_schema(args.schema)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "todo_snapshot.rs").write_text(rust_source(records), encoding="utf-8")
    (args.output / "TodoSnapshot.lean").write_text(lean_source(records), encoding="utf-8")


if __name__ == "__main__":
    main()
