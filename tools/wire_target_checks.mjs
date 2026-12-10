// Scoped target fixture; no source admission, structural codec or app parity.
// The real checked producer runs first; mutations are explicitly post-boundary
// alias observations. No global standard APIs or stable modules are replaced.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [forward, dispatcher, producer, boundary, authority, receipt] = process.argv.slice(2);
assert(receipt, "usage: CHECKS FORWARD DISPATCHER PRODUCER BOUNDARY TABLE RECEIPT");
assert(!existsSync(receipt), "refuse a stale receipt");
for (const file of [forward, dispatcher]) {
  assert(readFileSync(file, "utf8").includes(JSON.stringify(pathToFileURL(producer).href)), "bind generated producer companion");
}
const table = JSON.parse(readFileSync(authority, "utf8"));
assert.deepEqual(table.host_signatures.dom_read_json, [
  ["text"],
  "?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}",
]);
assert.equal(table.imports.dom_read_json[1], "dom_read_json");
const { dom_read_json } = await import(pathToFileURL(boundary));
const standards = { parse: JSON.parse, own: Object.hasOwn, array: Array.isArray };
const results = [];
try {
  for (const path of [forward, dispatcher]) {
    const { read } = await import(pathToFileURL(path));
    let observed;
    globalThis.afterCheckedWire = (wire) => { observed = wire; };
    localStorage.removeItem("saved");
    assert.equal(read(), 0);
    assert.equal(observed, null);
    localStorage.setItem("saved", "{ malformed");
    assert.equal(read(), 0);
    assert.equal(observed, null);
    // Structural failure is None at the existing producer boundary.
    localStorage.setItem("saved", '{"version":"1","next_id":1,"tasks":[]}');
    assert.equal(read(), 0);
    assert.equal(observed, null);
    for (const snapshot of [
      { version: 1, next_id: 1, tasks: [] },
      { version: 2, next_id: 0, tasks: [] }, // semantic invalidity stays Some
      { version: 1, next_id: 2, tasks: [{ id: 1, completed: false, title: "a\u0000é" }] },
    ]) {
      localStorage.setItem("saved", JSON.stringify(snapshot));
      assert.equal(read(), snapshot.version);
      assert.deepEqual(observed.value, snapshot);
      assert.deepEqual(dom_read_json("saved"), observed);
    }
    const events = [];
    let payload, wrapper, reads;
    globalThis.afterCheckedWire = (wire) => {
      wrapper = wire;
      payload = wire.value;
      reads = 0;
      Object.defineProperty(payload, "version", {
        get() {
          events.push("version");
          assert.equal(this, payload);
          reads++;
          // Replacement does not retarget the captured child token.
          Object.defineProperty(wrapper, "value", { value: { version: 99 }, configurable: true });
          return reads === 1 ? 3 : 7;
        },
      });
      Object.defineProperty(wire, "value", {
        get() { events.push("value"); return payload; },
        configurable: true,
      });
    };
    assert.equal(read(), 7);
    assert.deepEqual(events, ["value", "version", "version"]);
    for (const error of [new TypeError("late"), new RangeError("late"), new Error("late")]) {
      let count = 0;
      globalThis.afterCheckedWire = (wire) => {
        Object.defineProperty(wire.value, "version", { get() { count++; throw error; } });
      };
      assert.throws(() => read(), (caught) => caught === error);
      assert.equal(count, 1, "failure suppresses the next read");
      globalThis.afterCheckedWire = (wire) => {
        Object.defineProperty(wire, "value", { get() { throw error; } });
      };
      assert.throws(() => read(), (caught) => caught === error);
    }
    // The producer contract is trusted, not rerun after a hostile alias write.
    globalThis.afterCheckedWire = (wire) => { delete wire.value; };
    assert.throws(() => read(), TypeError, "missing value is not normalized to None");
    results.push({ path, passed: true, route: path === forward ? "forward" : "dispatcher" });
  }
  assert.equal(JSON.parse, standards.parse);
  assert.equal(Object.hasOwn, standards.own);
  assert.equal(Array.isArray, standards.array);
  const identity = (path) => ({ path, bytes: readFileSync(path).length,
    sha256: createHash("sha256").update(readFileSync(path)).digest("hex") });
  writeFileSync(receipt, JSON.stringify({
    scope: "Scoped Core/Oxc target observation, real checked producer; dynamic controls are post-normalizer aliases, not native Rust evidence or app parity",
    artifacts: [forward, dispatcher, producer, boundary, authority].map(identity), results,
    passed: true,
  }, null, 2) + "\n");
} finally {
  delete globalThis.afterCheckedWire;
  localStorage.removeItem("saved");
}
