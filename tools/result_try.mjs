import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const numbers = [0, 1, 2, 7, 49, 50, 51, 100, 0xfffffffe, 0xffffffff];
const cases = [];
for (const a of numbers) {
  for (const b of numbers) {
    cases.push(["checked_sub", a, b], ["recover", a, b], ["describe", a, b], ["nested", a, b], ["widen", a, b]);
    for (const c of [0, 1, 50, 0xffffffff]) cases.push(["span", a, b, c], ["chain", a, b, c]);
    for (const on of [false, true]) cases.push(["guarded", on, a, b]);
  }
}

const lines = cases.map(entry => entry.join(" "));
const expected = execFileSync(native, { encoding: "utf8", input: lines.join("\n") + "\n" })
  .trim().split("\n");
assert.equal(expected.length, cases.length);
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  assert.deepStrictEqual(js[name](...args), JSON.parse(expected[index]), lines[index]);
}
const panics = expected.filter(value => value === "panic").length;
console.log(`Rust and JavaScript agree on ${cases.length} Result and ? cases (${panics} panics).`);
