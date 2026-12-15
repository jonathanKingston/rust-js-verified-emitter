// Build tooling only. Never execute JavaScript from the directory being checked.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { lstatSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { buildSync } from "esbuild";

const here = fileURLToPath(new URL(".", import.meta.url));
const [bundle, action, directory, ...rest] = process.argv.slice(2);
if (!bundle || rest.length || (action && (!directory || !["--emit", "--check"].includes(action)))) {
  throw new Error("Usage: node check.mjs AENEAS_BUNDLE [--emit NEW_DIR | --check CLOCK_DIR]");
}

async function exercise(file) {
  const { timing, seconds } = await import(pathToFileURL(file));
  for (let bpm = 60; bpm <= 180; bpm++) {
    for (let swing = 0; swing <= 35; swing++) {
      const base = Math.round(15_000_000 / bpm);
      const delta = Math.round(base * swing / 100);
      for (const offbeat of [false, true]) {
        const t = timing(bpm, swing, offbeat);
        assert.deepEqual(t, { base, delta, phase: Number(offbeat) });
        const interval = t.phase ? t.base - t.delta : t.base + t.delta;
        assert.equal(seconds(interval), (offbeat ? base - delta : base + delta) / 1_000_000);
      }
    }
  }
  assert.throws(() => timing(0, 0, false), /Rust panic/);
  assert.throws(() => timing(60, 0xffffffff, false), /Rust panic/);
  assert.throws(() => timing(60.5, 0, false), RangeError);
  assert.throws(() => timing(60, -1, false), RangeError);
  assert.throws(() => timing(60, 0, 0), TypeError);
  assert.throws(() => seconds("123"), TypeError);
}

function compare(dir, expected) {
  for (const [name, bytes] of expected) {
    const path = join(dir, name);
    if (!lstatSync(path).isFile() || !readFileSync(path).equals(bytes)) {
      throw new Error("Staged file differs from fresh build: " + name);
    }
  }
}

const revision = execFileSync(resolve(bundle, "charon"), ["version"], { encoding: "utf8" });
assert.match(revision, /e24d723784bbaf54f33165d3b50ef1fe056de168/, "Use the pinned Charon bundle");

const temp = mkdtempSync(join(tmpdir(), "vetch-controls-"));
try {
  const raw = join(temp, "controls.mjs");
  execFileSync("bash", [
    resolve(here, "../../tools/compile_crate.sh"), resolve(bundle), here,
    join(here, "bindings.json"), raw,
  ], { stdio: "inherit" });

  // Keep the Lean runtime separate so the other clocks can share its exact bytes.
  const { outputFiles, metafile } = buildSync({
    absWorkingDir: temp, entryPoints: ["controls.mjs"], outfile: "served.mjs",
    format: "esm", minify: true, write: false, metafile: true,
  });
  const output = metafile.outputs["served.mjs"];
  assert.deepEqual(output.exports, ["seconds", "timing"]);
  assert.deepEqual(output.imports.map(i => [i.kind, i.path]), [["import-statement", "./scalar.mjs"]]);
  const files = new Map([
    ["controls.mjs", Buffer.from(outputFiles[0].contents)],
    ["scalar.mjs", readFileSync(join(temp, "scalar.mjs"))],
  ]);

  const served = join(temp, "served.mjs");
  writeFileSync(served, files.get("controls.mjs"));
  await exercise(raw);
  await exercise(served);
  console.log("8,712 timing cases passed on both raw and minified output.");

  // A stale runtime must fail even if the control module still matches.
  const probe = join(temp, "probe");
  mkdirSync(probe);
  for (const [name, bytes] of files) writeFileSync(join(probe, name), bytes);
  compare(probe, files);
  for (const [name, bytes] of files) {
    writeFileSync(join(probe, name), Buffer.concat([bytes, Buffer.from(" ")]));
    assert.throws(() => compare(probe, files), /differs from fresh build/);
    writeFileSync(join(probe, name), bytes);
  }

  if (action === "--check") compare(directory, files);
  if (action === "--emit") {
    mkdirSync(directory);
    for (const [name, bytes] of files) writeFileSync(join(directory, name), bytes, { flag: "wx" });
  }
  for (const [name, bytes] of files) {
    console.log(createHash("sha256").update(bytes).digest("hex"), name);
  }
} finally {
  rmSync(temp, { recursive: true, force: true });
}
