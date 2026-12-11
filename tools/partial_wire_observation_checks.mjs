// Partial restricted-AST observation only; not a typed codec or app milestone.
// Uses unchanged real dom_read_json and native task-owned Node localStorage.
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { readFileSync, writeFileSync } from "node:fs";
import { createHash, randomUUID } from "node:crypto";
const [generated, boundary, receipt] = process.argv.slice(2);
assert(receipt, "usage: CHECKS GENERATED.mjs BOUNDARY.mjs RECEIPT.json");
const m = await import(pathToFileURL(generated));
const { dom_read_json } = await import(pathToFileURL(boundary));
const api = {
  parse: JSON.parse,
  hasOwn: Object.hasOwn,
  get: localStorage.getItem,
  set: localStorage.setItem,
};
const key = "partial-wire-" + randomUUID();
try {
  localStorage.removeItem(key);
  assert.equal(m.observeStorage(key), null);
  localStorage.setItem(key, "{ invalid");
  assert.equal(m.observeStorage(key), null);
  localStorage.setItem(
    key,
    JSON.stringify({ version: 1, next_id: 1, tasks: [] }),
  );
  const stored = m.observeStorage(key);
  assert.deepEqual(stored, [{ version: 1, next_id: 1, tasks: [] }, 1]);
  localStorage.setItem(
    key,
    JSON.stringify({ version: 2, next_id: 0, tasks: [] }),
  );
  const semantic = m.observeStorage(key);
  assert.equal(semantic[1], 2);
  assert.equal(
    semantic[0].next_id,
    0,
    "no semantic normalization in a partial observation",
  );
  localStorage.setItem(
    key,
    JSON.stringify({ version: 1, next_id: 1, tasks: [] }),
  );
  const wire = dom_read_json(key),
    payload = wire.value;
  assert.equal(m.observeWire(wire)[0], payload, "no payload copy");
  let reads = 0;
  Object.defineProperty(payload, "version", {
    configurable: true,
    get() {
      reads++;
      return 2;
    },
  });
  const partial = m.observeWire(wire);
  assert.equal(partial[0], payload);
  assert.equal(partial[1], 2);
  assert.equal(reads, 1);
  for (const error of [
    new TypeError("owned getter"),
    new RangeError("owned getter"),
  ]) {
    Object.defineProperty(payload, "version", {
      configurable: true,
      get() {
        throw error;
      },
    });
    assert.throws(
      () => m.observeWire(wire),
      (caught) => caught === error,
    );
  }
  assert.equal(m.observeWire(null), null);
  assert.throws(() => m.observeWire(undefined), TypeError);
  const first = { version: 3 },
    next = { version: 4 };
  let children = 0;
  const changing = {
    get value() {
      children++;
      return children === 1 ? first : next;
    },
  };
  const captured = m.observeWire(changing);
  assert.equal(captured[0], first);
  assert.equal(captured[1], 3);
  assert.equal(children, 1);
  assert.deepEqual(m.observeWire(changing), [next, 4]);
  assert.equal(JSON.parse, api.parse);
  assert.equal(Object.hasOwn, api.hasOwn);
  assert.equal(localStorage.getItem, api.get);
  assert.equal(localStorage.setItem, api.set);
  const sha = (p) => createHash("sha256").update(readFileSync(p)).digest("hex");
  writeFileSync(
    receipt,
    JSON.stringify(
      {
        valid: true,
        scope:
          "Only strict null/value/version observations constructed by restricted Oxc syntax. Real checked storage wrapper and native task-owned storage; no Core host signatures, wire codec, compiler admission or app parity.",
        generated,
        generatedSha256: sha(generated),
        boundary,
        boundarySha256: sha(boundary),
        standardApisUnchanged: true,
        controls: [
          "normal None",
          "malformed JSON None",
          "Some empty snapshot",
          "semantic-invalid snapshot stays Some",
          "same payload identity",
          "single version getter observation",
          "TypeError and RangeError identity",
          "null distinct from undefined",
          "captured child identity",
        ],
      },
      null,
      2,
    ) + "\n",
  );
  console.log("Partial checked-storage wire observations PASS");
} finally {
  localStorage.removeItem(key);
}
