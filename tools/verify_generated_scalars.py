"""Compare compiler output for generated Rust programs through the normal entry points."""

from itertools import product
import json
import random
import subprocess


def program():
    comparisons = {"eq": "==", "ne": "!=", "lt": "<", "gt": ">"}
    arithmetic = {"add": "+", "sub": "-"}
    functions = {}
    for (predicate, comparison), (operation, operator), swapped in product(
        comparisons.items(), arithmetic.items(), [False, True]
    ):
        first, second = ("right", "left") if swapped else ("left", "right")
        name = f"word_{predicate}_{operation}_{int(swapped)}"
        functions[name] = f"""pub fn {name}(x: u32, y: u32, flag: bool) -> u32 {{
    let mut left = x;
    let mut right = y;
    if (x {comparison} y) != flag {{
        let saved = left;
        left = right;
        right = saved;
        let _discarded = {first} {operator} {second};
    }} else if !flag {{
        right = 2147483648;
    }} else {{
        left = 1;
    }}
    if flag {{ {first} {operator} {second} }} else {{ {second} }}
}}"""
    for predicate, comparison in comparisons.items():
        name = f"bool_{predicate}"
        functions[name] = f"""pub fn {name}(x: u32, y: u32, flag: bool) -> bool {{
    let small = x {comparison} y;
    (!flag && small) || (flag && (x + y {comparison} x - y))
}}"""
    return functions


def samples():
    boundaries = [0, 1, 2, 3, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFFFF]
    random_source = random.Random(0x5CA1A2)
    wide = [(random_source.getrandbits(32), random_source.getrandbits(32)) for _ in range(24)]
    return [(x, y, flag) for x, y in [*product(boundaries, repeat=2), *wide]
            for flag in (False, True)]


def verify(root, bundle, rust_env, temp):
    functions = program()
    inputs = samples()
    words = [tuple(str(value).lower() for value in row) for row in inputs]
    source = temp / "generated_scalars.rs"
    source.write_text("\n\n".join(functions.values()))
    native_source = temp / "generated_scalars_native.rs"
    native_source.write_text("\n".join([
        "mod generated_scalars;",
        "fn main() {",
        "    std::panic::set_hook(Box::new(|_| {}));",
        "    let inputs: &[(u32, u32, bool)] = &[",
        *(f"        ({x}, {y}, {flag})," for x, y, flag in words),
        "    ];",
        *(f"""    for &(x, y, flag) in inputs {{
        match std::panic::catch_unwind(|| generated_scalars::{name}(x, y, flag)) {{
            Ok(value) => println!("{{value}}"),
            Err(_) => println!("panic"),
        }}
    }}""" for name in functions),
        "}",
    ]))
    native = temp / "generated-scalars-native"
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=on", native_source,
                    "-o", native], cwd=root, env=rust_env, check=True)
    values = subprocess.check_output([native], text=True).splitlines()
    if len(values) != len(inputs) * len(functions) or "panic" not in values:
        raise AssertionError("native scalar corpus must report every result and exercise traps")
    expected = {name: values[index:index + len(inputs)]
                for index, name in zip(range(0, len(values), len(inputs)), functions)}

    llbc = temp / "generated-scalars.llbc"
    subprocess.run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                    "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-type=lib",
                    "--edition=2024", "-C", "overflow-checks=on", source],
                   cwd=root, env=rust_env, check=True)
    target = root / "target/emitter/debug"
    bindings = temp / "generated-scalars-bindings.json"

    def emit(name, options, exports):
        output = temp / f"generated-scalars-{name}.mjs"
        bindings.write_text(json.dumps(options))
        subprocess.run([target / "llbc-emit-js", llbc, output, bindings], cwd=root, check=True)
        return {"name": name, "file": str(output), "exports": list(exports)}

    profiles = []
    for readable, compact in product([False, True], repeat=2):
        profiles.append(emit(f"readable-{readable}-compact-{compact}", {
            "readable_locals": readable, "compact_locals": compact,
        }, functions))

    stdin = "".join(" ".join(row) + "\n" for row in words)
    for name in functions:
        interpreted = subprocess.check_output([target / "scalar-core-check", llbc, name],
                                              cwd=root, input=stdin, text=True).splitlines()
        if len(interpreted) != len(inputs):
            raise AssertionError(f"Core interpreter returned the wrong number of rows for {name}")
        for args, actual, wanted in zip(inputs, interpreted, expected[name]):
            if actual != wanted:
                raise AssertionError(f"Core interpreter {name}{args} returned {actual}, expected {wanted}")
        profiles.append(emit(f"core-{name}", {"scalar_core_root": name, "export_only": [name]}, [name]))

    manifest = temp / "generated-scalars.json"
    manifest.write_text(json.dumps({"inputs": inputs, "expected": expected, "profiles": profiles}))
    subprocess.run(["node", root / "tools/generated_scalars.mjs", manifest], cwd=root, check=True)
    print(f"Generated {len(functions)} scalar programs with {len(inputs)} inputs each. "
          "Native Rust, the Core interpreter, and five output modes agree.", flush=True)
