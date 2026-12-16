#!/usr/bin/env python3
"""Build or check one standalone Vetch demo module."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CHARON_COMMIT = "e24d723784bbaf54f33165d3b50ef1fe056de168"
TOOLCHAIN = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]


def run(executable, *args, cwd=None, env=None):
    command = [str(executable), *map(str, args)]
    result = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        detail = "\n".join((result.stdout + result.stderr).splitlines()[-80:])
        raise ValueError(f"{shlex.join(command)} failed ({result.returncode}):\n{detail}")
    return result.stdout.strip()


def publish(outputs, check):
    if check:
        for staged, output in outputs:
            if not output.is_file() or output.read_bytes() != staged.read_bytes():
                raise ValueError(f"generated output is missing or stale: {output}")
        return

    nearby = []
    try:
        for staged, output in outputs:
            output.parent.mkdir(parents=True, exist_ok=True)
            fd, name = tempfile.mkstemp(prefix=f".{output.name}.", dir=output.parent)
            os.close(fd)
            nearby.append((Path(name), output))
            shutil.copyfile(staged, name)
            os.chmod(name, output.stat().st_mode & 0o777 if output.is_file() else 0o644)
        for staged, output in nearby:
            os.replace(staged, output)
    finally:
        for staged, _ in nearby:
            staged.unlink(missing_ok=True)


def build(args):
    source = args.source.resolve(strict=True)
    output = args.output.absolute()
    if source.suffix != ".rs" or output.suffix != ".mjs":
        raise ValueError("expected a .rs source and .mjs output")
    bindings = args.bindings or source.with_name("bindings.json")
    browser_manifest = args.browser_bindings
    browser_output = args.browser_output
    rust_declarations = args.browser_rust_declarations
    if bool(browser_manifest) != bool(browser_output):
        raise ValueError("--browser-bindings and --browser-output must be used together")
    if args.browser_bindgen and not browser_manifest:
        raise ValueError("--browser-bindgen requires --browser-bindings and --browser-output")
    if rust_declarations:
        if not browser_manifest:
            raise ValueError("--browser-rust-declarations needs --browser-bindings and --browser-output")
        rust_declarations = rust_declarations.absolute()
        if (rust_declarations.suffix != ".rs" or rust_declarations.parent.resolve() != source.parent
                or rust_declarations.resolve() == source):
            raise ValueError("Rust declarations must be a separate .rs file beside the Rust source")
    if browser_manifest:
        browser_manifest = browser_manifest.resolve(strict=True)
        browser_output = browser_output.absolute()
        manifest = json.loads(browser_manifest.read_text())
        if (not isinstance(manifest, dict) or manifest.get("core") != "./" + output.name
                or output.parent.resolve() != browser_output.parent.resolve()):
            raise ValueError("browser output and Rust module must be adjacent and match the browser manifest core path")
        if browser_output.suffix != ".mjs" or browser_output.resolve() == output.resolve():
            raise ValueError("browser output must be a distinct .mjs file")
    charon = Path(args.charon).resolve(strict=True)
    emitter = Path(args.emitter).resolve(strict=True)
    if not run(charon, "version").endswith(f"({CHARON_COMMIT})"):
        raise ValueError(f"Charon must be pinned to {CHARON_COMMIT}")
    if run(charon, "toolchain-version") != TOOLCHAIN:
        raise ValueError(f"Charon toolchain must be {TOOLCHAIN}")
    crate = re.sub(r"[^a-zA-Z0-9_]", "_", source.stem)
    if not crate or crate[0].isdigit():
        crate = "demo_" + crate

    with tempfile.TemporaryDirectory(prefix="vetch-demo-") as directory:
        temp = Path(directory).resolve()
        llbc = temp / f"{crate}.llbc"
        staged = (temp / "core") / output.name
        staged.parent.mkdir()
        outputs = [(staged, output)]
        if browser_manifest:
            executable = Path(args.browser_bindgen or os.getenv("VETCH_BROWSER_BINDGEN")
                              or emitter.with_name("browser-host-bindgen")).resolve(strict=True)
            staged_browser = (temp / "browser") / browser_output.name
            staged_browser.parent.mkdir()
            run(executable, browser_manifest, staged_browser)
            if not args.bindings:
                bindings = temp / "bindings.json"
                run(executable, browser_manifest, "--bindings", bindings, browser_output.name)
            outputs.append((staged_browser, browser_output))
        compile_source = source
        if rust_declarations:
            rust_dir = temp / "source"
            rust_dir.mkdir()
            staged_rust = rust_dir / rust_declarations.name
            run(executable, browser_manifest, "--rust-declarations", staged_rust)
            compile_source = rust_dir / source.name
            shutil.copyfile(source, compile_source)
            outputs.append((staged_rust, rust_declarations))
        run(charon, "rustc", "--preset=aeneas", "--sysroot=default",
            "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--",
            "--crate-name", crate, "--crate-type=lib", "--edition=2024",
            "--out-dir", temp, compile_source.name, cwd=compile_source.parent,
            env={**os.environ, "RUST_LOG": "error"})
        bindings = bindings.resolve(strict=True)
        if browser_manifest:
            arities = temp / "export-arities.json"
            run(emitter, llbc, staged, bindings, "--export-arities", arities)
            run(executable, browser_manifest, "--check-exports", arities)
        else:
            run(emitter, llbc, staged, bindings)
        publish(outputs, args.check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bindings", type=Path, help="defaults to bindings.json beside source")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--charon", default=os.getenv("CHARON"), help="defaults to CHARON")
    parser.add_argument("--emitter", default=os.getenv("VETCH_EMITTER"), help="defaults to VETCH_EMITTER")
    parser.add_argument("--browser-bindings", type=Path, help="optional browser binding manifest")
    parser.add_argument("--browser-output", type=Path, help="output for generated browser bindings")
    parser.add_argument("--browser-rust-declarations", type=Path,
                        help="generate the Rust import declarations beside a standalone source")
    parser.add_argument("--browser-bindgen", type=Path,
                        help="defaults to VETCH_BROWSER_BINDGEN or the emitter's sibling binary")
    args = parser.parse_args()
    if not args.charon or not args.emitter:
        parser.error("pass --charon and --emitter, or set CHARON and VETCH_EMITTER")
    try:
        build(args)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
