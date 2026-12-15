// Exercise a selected public callee and an unexported helper from the
// same extraction. Only this test driver invokes the reference compiler.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { compareHistories } from "./payload_graph.mjs";

const [input, reference, scalar, owned, live, tsc, out] = process.argv.slice(2).map(p => resolve(p));
assert(out, "expected INPUT OLD_COMPILER SCALAR_MJS OWNED_DRIVER LIVE_DRIVER TSC NEW_OUTPUT");
mkdirSync(out);
const path = name => join(out, name);
const load = name => import(pathToFileURL(path(name + ".mjs")));
const run = (bin, ...args) => execFileSync(bin, args, { input: "", timeout: 30000 });
const save = (name, data) => {
  writeFileSync(path(name), typeof data === "string" ? data : JSON.stringify(data) + "\n", { flag: "wx" });
  return path(name);
};

copyFileSync(scalar, path("scalar.mjs"));
let checks = "";
for (const [name, roots, reads] of [["single", ["forward"], 4], ["both", ["forward", "consume"], 7]]) {
  const manifest = save(name + ".json", {
    roots, exports: roots.map((name, i) => ({ name, function: i })), boundary: "checked_rust_scalars",
  });
  run(reference, input, path(name + ".old.mjs"), save(name + ".bindings.json", { export_only: roots }));
  run(owned, input, manifest, path(name + ".owned.mjs"));
  run(live, input, manifest, path(name + ".live.mjs"));
  assert.deepEqual(readFileSync(path(name + ".live.d.mts")), readFileSync(path(name + ".owned.d.mts")));
  checks += `import * as old_${name} from "./${name}.old.mjs";
import * as live_${name} from "./${name}.live.mjs";
const to_${name}: typeof old_${name} = live_${name};
const from_${name}: typeof live_${name} = old_${name};\n`;

  const [before, snapshot, after] = await Promise.all(["old", "owned", "live"].map(k => load(name + "." + k)));
  for (const mod of [before, snapshot, after]) {
    assert.deepEqual(Object.keys(mod), [...roots].sort());
    let n = 0;
    const result = mod.forward({ $tag: "Value", get _0() { return ++n; } });
    assert.equal(result, mod === snapshot ? 1 : reads);
    assert.equal(n, result);
  }
  const histories = compareHistories(before, after, [
    ["forward", [{ $tag: "Value", _0: 7 }], "change"],
    ["forward", [{ $tag: "Missing" }], "stable"],
  ]);
  save(name + ".traces.json", histories);
  // A thrown value can even resemble a generated panic. Preserve it,
  // the getter's earlier writes, and its finally on the last body read.
  const tokens = [null, undefined, -0, NaN, Symbol("stop"), Object.freeze(Error("Rust panic"))];
  for (const mod of [before, after]) {
    for (const token of tokens) {
      let writes = 0, cleanup = 0, caught = false;
      try {
        mod.forward({ $tag: "Value", get _0() {
          try {
            if (++writes === reads) throw token;
            return writes;
          } finally { cleanup++; }
        } });
      } catch (error) {
        assert(Object.is(error, token));
        caught = true;
      }
      assert(caught);
      assert.deepEqual([writes, cleanup], [reads, reads]);
    }
  }
  console.log({ name, reads, cuts: histories.reduce((n, h) => n + h.trace.length, 0), tokens: tokens.length });
}
run(tsc, "--strict", "--noEmit", "--module", "NodeNext", "--target", "ES2022", save("equivalent.mts", checks));
