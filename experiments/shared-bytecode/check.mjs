import assert from "node:assert/strict";
import { readFileSync as read } from "node:fs";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";
import { groups, out, keys, engines, native, fast } from "./common.mjs";

const load = (file) => import(pathToFileURL(out(file + ".mjs")));
const suite = { hand: await load("hand"), direct: await load("direct") };
const program = read(out("library.bin"));
const gzip = (bytes) => gzipSync(bytes, { level: 9 }).length;
const price = (name) => gzip(read(out(name)));
const costs = ["hand", "direct"].map((name) => ({
  name,
  cold: price(name + ".mjs"),
  second: price(name + ".mjs"),
}));

// Node lacks file: fetch. Serve the same two inputs to the split modules.
// Any network request from a self-contained module fails the check.
const fetchFile = (url) => {
  if (url.href === pathToFileURL(out("w.wasm")).href)
    return new Response(read(out("w.wasm")), { headers: { "Content-Type": "application/wasm" } });
  assert.equal(url.href, pathToFileURL(out("app/0.bin")).href);
  return new Response(program);
};
for (const engine of engines) {
  const runtime = price(engine + ".mjs") + (engine === "wasm" ? price("w.wasm") : 0);
  for (const plan of ["base", "both"]) {
    const mode = engine + "-" + plan;
    const second = price("app/" + mode + ".mjs") + gzip(program);
    const single = price("one-" + mode + ".mjs");
    costs.push(
      { name: mode, cold: runtime + second, second },
      { name: "one-" + mode, cold: single, second: single },
    );
    for (const prefix of ["app/", "one-"]) {
      const id = prefix + mode;
      globalThis.fetch = prefix === "app/" ? fetchFile : () => assert.fail("unexpected request");
      const { default: api, fallback } = await load(id);
      suite[id] = api;
      assert.equal(!!fallback, plan === "both");
      if (fallback) {
        assert.deepEqual(keys.filter((k) => api[k] !== fallback[k]).sort(), [...fast].sort());
        suite[id + "-fallback"] = fallback;
      }
    }
  }
}
for (const api of Object.values(suite)) {
  assert.deepEqual(Object.keys(api).sort(), [...keys].sort());
  for (const k of keys) assert.equal(api[k].length, suite.hand[k].length);
}
const shapes = {
  decimal: ["value", "end"],
  clock: ["hours", "minutes", "seconds"],
  ledger: ["closing", "lowest", "postings"],
  offset: ["west", "minutes"],
  date: ["year", "month", "day", "leap"],
  ...groups.factors.fields,
  ...groups.returns.fields,
};
const rows = Object.values(groups).flatMap((g) => g.cases());
const answers = native(rows);
assert.deepEqual([...new Set(rows.map((row) => row[0]))].sort(), [...keys].sort());
let panics = 0;
for (const [i, [key, bytes, args]] of rows.entries()) {
  const buffer = Uint8Array.from([17, ...bytes, 19]).subarray(1, -1);
  const failed = answers[i] === "panic";
  if (failed) panics++;
  let expected;
  for (const [name, api] of Object.entries(suite)) {
    const call = () => api[key](buffer, ...args);
    const label = name + " " + key + " " + i;
    if (failed) {
      assert.throws(call, { name: "Error", message: "Rust panic" }, label);
    } else {
      const value = call();
      if (name === "hand") {
        const fields = shapes[key];
        const line = fields ? fields.map((k) => +value[k]).join(" ") : String(+value);
        assert.equal(line, answers[i], label);
        expected = value;
      } else assert.deepEqual(value, expected, label);
    }
  }
}
for (const api of Object.values(suite)) {
  const b = new Uint8Array(65538).fill(1);
  for (const fn of fast) {
    const saved = api[fn](b, 0);
    assert.throws(() => api[fn](b, 0xffffffff), /Rust panic/);
    assert.deepEqual(saved, suite.hand[fn](b, 0));
    assert.deepEqual(api[fn](b.subarray(0, 2), 7), suite.hand[fn](b.subarray(0, 2), 7));
    assert.throws(() => api[fn]([], 0), TypeError);
    assert.throws(() => api[fn](b, -1), RangeError);
  }
}
console.log({
  exports: keys.length,
  cases: rows.length,
  panics,
  comparisons: rows.length * Object.keys(suite).length,
  raw: program.length,
  gzip: gzip(program),
});
console.table(costs);
