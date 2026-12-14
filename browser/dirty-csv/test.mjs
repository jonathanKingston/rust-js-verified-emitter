import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { normalize } from "./contract.mjs";
import { inspect } from "./fields.mjs";
import { cases } from "./cases.mjs";
import { run as papa } from "./assets/papa.mjs";

// Exercise the actual static modules. Only the file transport is substituted.
globalThis.fetch = async (url) =>
  new Response(await readFile(url), {
    headers: {
      "Content-Type": url.pathname.endsWith(".wasm") ? "application/wasm" : "application/octet-stream",
    },
  });
const engines = await Promise.all(
  ["emitted", "direct", "jsvm", "wasmvm"].map((name) => import("./assets/" + name + ".mjs")),
);
const trials = cases.flatMap((test) =>
  [1, 2, 3, 7, 31, 4096].map((size) => ({ test, size, bytes: Buffer.from(test[1]) })),
);
const input = trials
  .map(({ bytes, size }) => size + " " + Buffer.from(normalize(bytes)).toString("hex") + "\n")
  .join("");
const traces = execFileSync("work/native", { input, encoding: "utf8", maxBuffer: 8 << 20 }).split("\n");
let events = 0;
for (const [
  index,
  {
    test: [name, , rows, codes = [], agreement = [true, true]],
    size,
    bytes,
  },
] of trials.entries()) {
  assert.equal(normalize(bytes, size), normalize(bytes), name);
  const trace = traces[index].split(",");
  let n = 0;
  const expected = inspect(
    (chunk, at, state) => {
      const value = trace[n++];
      const event = { end: Number(value.slice(0, -2)), state: +value.at(-2), kind: +value.at(-1) };
      for (const engine of engines) assert.deepEqual(engine.scan(chunk, at, state), event, name);
      return event;
    },
    bytes,
    size,
  );
  assert.equal(n, trace.length - 1);
  events += n;
  if (rows) assert.deepEqual(expected.rows, rows, name);
  if (name !== "timed")
    assert.deepEqual(
      expected.issues.map((i) => i.row + ":" + i.code),
      codes,
      name,
    );
  for (const engine of engines) assert.deepEqual(engine.run(bytes, size), expected, name);
  const reference = papa(bytes, size);
  assert.deepEqual(
    ["rows", "issues"].map((key) => JSON.stringify(expected[key]) === JSON.stringify(reference[key])),
    agreement,
    name,
  );
}
for (const { run } of [...engines, { run: papa }]) assert.throws(() => run(Uint8Array.of(0xff)), TypeError);
console.log(trials.length, "trials,", events, "native events checked on four backends");

// Pin the reference's recovery as observed behavior, independently of the
// Rust fixtures. A different mismatch must not silently replace it.
const referenceCase = (name) => papa(Buffer.from(cases.find(([key]) => key === name)[1]));
assert.deepEqual(referenceCase("bare"), {
  rows: [
    ["a", "b"],
    ["1", 'x"y'],
  ],
  issues: [],
});
assert.deepEqual(referenceCase("space"), { rows: [["x", "2"]], issues: [] });
assert.deepEqual(referenceCase("unclosed"), {
  rows: [["x", "👋\n"]],
  issues: [{ row: 1, code: "MissingQuotes" }],
});
assert.deepEqual(referenceCase("suffix"), {
  rows: [["x", 'a"b\n2,z\n']],
  issues: [
    { row: 1, code: "InvalidQuotes" },
    { row: 1, code: "MissingQuotes" },
  ],
});
const sampleReference = referenceCase("sample");
assert.equal(sampleReference.rows.length, 10);
assert.deepEqual(sampleReference.rows.at(-1), ["A09", "Burundi", "25", 'Tea"leaf\nA10,Panamá,12,Citrus\n']);
assert.deepEqual(sampleReference.issues, [
  { row: 4, code: "Width", actual: 3, expected: 4 },
  { row: 6, code: "Width", actual: 5, expected: 4 },
  { row: 10, code: "InvalidQuotes" },
  { row: 10, code: "MissingQuotes" },
]);
