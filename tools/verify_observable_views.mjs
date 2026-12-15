// Usage: node tools/verify_observable_views.mjs COMPARISON NEW_RECEIPT.json
// Read only the independent references and the selected explicit artifacts.
// The driver does not compile, retry with different authority or replace files.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { cleanup } from "./observable_views/cleanup.mjs";
import { guards } from "./observable_views/guards.mjs";
import { lengths } from "./observable_views/length.mjs";
import { live } from "./observable_views/live.mjs";
import { malformed } from "./observable_views/malformed.mjs";
import { ordinary } from "./observable_views/ordinary.mjs";
import { payload } from "./observable_views/payload.mjs";

const [dir, output, ...rest] = process.argv.slice(2);
assert(output && !rest.length, "expected comparison directory and new receipt file");
const sha = file => createHash("sha256").update(readFileSync(file)).digest("hex");
const summary = {};
const evidence = { scalar: sha(join(dir, "scalar.mjs")), modules: {}, summary };
const model = ["new_model", "dispatch", "edit", "set_all", "clear_completed", "view", "snapshot", "restore"];
for (const [name, exports] of [
  ["todo", model], ["todo_json_fixture", [...model, "encode", "decode"]],
  ["payload_enum", ["shape", "perimeter", "score", "reshape", "event", "tag", "tagged_size", "pair"]],
]) {
  const files = {};
  async function load(suffix) {
    const base = join(dir, name + "." + suffix);
    files[suffix] = { js: sha(base + ".mjs"), types: sha(base + ".d.mts") };
    const module = await import(pathToFileURL(base + ".mjs"));
    assert.deepEqual(Object.keys(module), [...exports].sort());
    return module;
  }
  const before = await load("old"), after = await load("explicit");
  assert.notEqual(files.old.js, files.explicit.js);
  if (name === "payload_enum") {
    const observations = payload(before, after);
    evidence.modules[name] = { files, observations };
    summary[name] = { schedules: observations.length };
    continue;
  }
  const records = ordinary(before, after);
  const matched = live(before, after);
  const nested = cleanup(before, after);
  const invalid = malformed(before, after);
  const counter = guards(before, after);
  const length = lengths(before, after);
  evidence.modules[name] = { files, records, matched, nested, invalid, counter, length };
  summary[name] = {
    ordinary: records.length,
    matched: matched.length,
    injectionPoints: matched.reduce((n, x) => n + x.trace.length, 0),
    nested: nested.length, invalid: invalid.length, counter: counter.length, length: length.length,
  };
}
writeFileSync(output, JSON.stringify(evidence, null, 2) + "\n", { flag: "wx" });
console.log(summary);
