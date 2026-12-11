import assert from "node:assert/strict";
import { checkDomStorageBoundary } from "./dom_storage_boundary_checks.mjs";
import { unmount } from "../dist/todo-dom.mjs";
import { dom_hash, dom_read_json, dom_text_eq, dom_write_json } from "../dist/dom-checked.mjs";

assert.equal(dom_text_eq("🦀", "🦀"), true);
assert.throws(() => dom_text_eq("x", true), /expected text/);
assert.throws(() => dom_text_eq("\ud800", "x"), /expected text/);
assert.throws(() => dom_text_eq("x", "x", "extra"), /expected arity/);

// A lying platform must not be able to return a Boolean to Rust as a String.
globalThis.window = { location: { hash: true } };
assert.throws(dom_hash, /expected text/);
window.location.hash = "#/active";
assert.deepEqual(dom_hash(), { ok: "#/active" });
// A DOMException reaches Rust as Err(DomError); other errors still throw.
globalThis.DOMException ??= class DOMException extends Error {};
Object.defineProperty(window.location, "hash", {
  get() { throw new DOMException("blocked", "SecurityError"); },
  configurable: true,
});
assert.deepEqual(dom_hash(), { err: { name: "SecurityError" } });
Object.defineProperty(window.location, "hash", {
  get() { throw new RangeError("not a DOM error"); },
  configurable: true,
});
assert.throws(dom_hash, RangeError);

let stored = '{ "version": 1, "next_id": 2, "tasks": [{"id":1,"completed":true,"title":"🦀"}] }';
globalThis.localStorage = {
  getItem: () => stored,
  setItem: (_key, json) => { stored = json; },
};
const good = dom_read_json("test").value;
assert.equal(good.tasks[0].title, "🦀");
dom_write_json("test", good);
assert.deepEqual(JSON.parse(stored), good);
const validStorage = stored;
for (const bad of [NaN, -1, 0.5, 0x100000000, "1"]) {
  assert.throws(() => dom_write_json("test", { ...good, next_id: bad }), /expected u32/);
}
for (const [tasks, diagnostic] of [
  [Array(1), /expected record/],
  [[{ id: 1, completed: true }], /expected record/],
  [[{ ...good.tasks[0], title: "\ud800" }], /expected text/],
]) {
  assert.throws(() => dom_write_json("test", { ...good, tasks }), diagnostic);
}
assert.equal(stored, validStorage);
assert.deepEqual(dom_read_json("test").value, good);
stored = '{"version":1,"next_id":2,"tasks":[{"id":1,"completed":0,"title":"x"}]}';
assert.equal(dom_read_json("test"), null);
console.log("Lean-generated DOM guards rejected forged host results, malformed snapshots, and invalid arguments.");

const model = { tasks: [], next_id: 1, filter: 0 };
const app = { model, editing: { value: 8 }, listeners: [] };
// Host callbacks are typed: the exported entry guards reject forged app state,
// including listener handles that are not u32 Function records.
for (const forged of [
  { ...app, editing: 8 },
  { ...app, model: { ...model, filter: 9 } },
  { ...app, listeners: [{ raw: -1 }] },
  { ...app, listeners: [7] },
  "app",
]) {
  assert.throws(() => unmount(forged), /Invalid Rust value/);
}
console.log("The unmount entry guard rejected forged app state and listener handles.");

checkDomStorageBoundary({ dom_read_json, dom_write_json });
console.log("Typed storage boundary preserves None, identity, errors, getter order and signed zero.");
