import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const url = pathToFileURL(emitted);
const js = await import(url);
const keys = ["", "a", "b", "a\0", "é", "e\u0301", "😀", "日本語", "__proto__", "constructor"];
const cases = [];
for (const n of [0, 1, 0xffffffff, 42, 2]) {
  for (const key of keys) for (const text of keys) cases.push([key, text, n]);
}
const expected = execFileSync(native, {
  encoding: "utf8", input: cases.map(row => row.join("\t") + "\n").join(""),
}).trimEnd().split("\n");
assert.equal(expected.length, cases.length);
const labels = js.labels();
const texts = js.texts();
const show = result => result === null ? "-" : result.value;
for (const [i, [key, text, n]] of cases.entries()) {
  const actual = [js.definitions(key, text), show(js.read(labels, key)),
    show(js.put(labels, key, n)), show(js.put_text(texts, key, text)),
    show(js.read_text(texts, key)), n % 3 === 0 ? show(js.erase(labels, key)) : "-",
    js.count(labels), js.empty(labels)];
  assert.equal(actual.join("\t"), expected[i], JSON.stringify(cases[i]));
}
assert.equal(js.read(js.labels(), "a"), null);
assert.equal(js.erase(labels, "missing"), null);
const other = await import(url.href + "?other");
for (const foreign of [null, {}, new Map(), texts, other.labels()]) {
  assert.throws(() => js.count(foreign), TypeError);
}
assert.throws(() => js.put(labels, "\ud800", 7), TypeError);
assert.throws(() => js.put(labels, "x", -1), RangeError);
assert.equal(js.read(labels, "x"), null);
console.log("Rust and JavaScript agree on", cases.length, "stateful BTreeMap steps.");
