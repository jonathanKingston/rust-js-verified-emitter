import * as shared from "./shared.mjs";
import * as legacy from "./production.mjs";
import { begin, start } from "./dom-checked.mjs";

function check(ok, label) {
  if (!ok) throw new Error(label);
}
function equal(actual, expected, label) {
  check(JSON.stringify(actual) === JSON.stringify(expected),
    label + " " + JSON.stringify({ actual, expected }).slice(0, 800));
}

const events = ["submit", "change", "click", "dblclick", "focusout", "keydown", "hashchange"];
const key = "todos-rust-llbc";
const title = 'café "line" \\ 🦀';
const get = selector => document.querySelector(selector);
const firstHandlers = new Map();
function mount(mod, h) {
  return start(() => h.app = mod.mount(), state => mod.unmount(state));
}
function failure(run) {
  try { run(); } catch (e) { return e; }
  throw new Error("expected a failure");
}

function history(mod, mode) {
  get("#app").replaceChildren();
  localStorage.removeItem(key);
  const h = begin(mode);
  const counts = [];
  const report = () => ({
    trace: h.trace, added: h.added, removed: h.removed, counts,
    state: h.app, storage: localStorage.getItem(key),
  });
  if (["missing", "denied", "throw", "install"].includes(mode)) {
    const error = failure(() => mount(mod, h));
    if (mode === "missing" || mode === "denied") {
      check(error instanceof Error && error.message === "Rust panic", "query did not take panic path");
    } else check(error === h.failure, "lost mount exception");
    if (mode === "install") {
      equal(h.handlers.length, 3, "registration prefix");
      const event = new Event("submit", { bubbles: true, cancelable: true });
      get("form").dispatchEvent(event);
      check(!event.defaultPrevented, "failed mount still dispatches");
    }
    return report();
  }
  const stop = mount(mod, h);
  const { app, handlers } = h;
  const { model, listeners } = app;
  equal(h.added.map(([name]) => name), events, "registration order");
  equal(listeners.map(x => x.raw), h.added.map(x => x[1]), "registration identity");
  check(handlers.length === 7 && new Set(handlers).size === 7, "distinct targets");
  if (!firstHandlers.has(mod)) firstHandlers.set(mod, handlers);
  check(handlers.every((fn, i) => fn === firstHandlers.get(mod)[i]), "unstable target");
  for (const fn of handlers) {
    const bad = failure(() => fn({ ...app, model: { ...model, filter: 3 } }, { raw: 0 }));
    check(bad instanceof TypeError, "invalid state entered callback");
    const marker = {};
    const trapped = { get model() { throw marker; } };
    check(failure(() => fn(trapped, { get raw() { throw h.failure; } })) === marker,
      "state must be checked before event");
    check(failure(() => fn(app, { raw: "0" })) instanceof TypeError, "bad event admitted");
  }
  h.nest = true;
  get(".new-todo").value = title;
  get("form").requestSubmit();
  check(app.model === model && app.listeners === listeners, "lost live state");
  equal(model.tasks.map(t => t.title), [title], "submission");
  const dispatches = h.trace.filter(x => x[0] === "dispatch");
  equal(dispatches, [["dispatch", 0, 0, true], ["dispatch", 6, 0, true]], "nested listener order");
  const row = get(".todo-list li");
  row.querySelector(".toggle").click();
  check(model.tasks[0].done && get(".todo-list li") === row, "row update");
  row.querySelector("label").dispatchEvent(new MouseEvent("dblclick", { bubbles: true }));
  const field = row.querySelector(".edit");
  check(document.activeElement === field, "edit focus");
  const before = h.trace.length;
  field.dispatchEvent(new Event("keydown", { bubbles: true }));
  const miss = h.trace.slice(before);
  check(miss.some(t => t[0] === "cast" && !t[1]) && !miss.some(t => t[0] === "key"), "cast miss");
  field.value = "discard";
  const escape = new KeyboardEvent("keydown", { key: "Escape", bubbles: true, cancelable: true });
  field.dispatchEvent(escape);
  check(escape.defaultPrevented && app.editing === null, "Escape");
  equal(model.tasks[0].title, title, "escape retained text");
  check(h.trace.some(t => t[0] === "scroll" && JSON.stringify(t.slice(1)) === "[0,4,0,0]"), "missing typed scroll");
  if (mode === "quota") equal(localStorage.getItem(key), null, "quota persisted");
  else equal(JSON.parse(localStorage.getItem(key)).tasks[0].title, title, "stored text");
  row.querySelector("label").dispatchEvent(new MouseEvent("dblclick", { bubbles: true }));
  row.querySelector(".edit").value = "Saved on blur";
  get(".new-todo").focus();
  equal(model.tasks[0].title, "Saved on blur", "focusout");
  get(".clear-completed").click();
  equal(model.tasks.length, 0, "click");
  const entries = h.trace.filter(t => t[0] === "dispatch");
  equal([...new Set(entries.map(t => t[1]))].sort(), [0, 1, 2, 3, 4, 5, 6], "callback coverage");
  check(entries.every(([, , depth, same]) => !depth && same), "state or queue changed");
  if (mode === "remove") check(failure(stop) === h.failure, "lost removal exception");
  else stop();
  stop();
  const removed = mode === "remove" ? 3 : 7;
  equal(h.removed, h.added.slice(0, removed).map(([kind, id], i) => [kind, id, 6 - i]), "remove order");
  equal(listeners.length, 7 - removed, "original listener array");
  const size = h.trace.length;
  get("form").dispatchEvent(new Event("submit", { bubbles: true, cancelable: true }));
  window.dispatchEvent(new Event("hashchange"));
  equal(h.trace.length, size, "dispatch after stop");
  counts.push(handlers.length, listeners.length);
  return report();
}

// Verify real removals separately from the dispatcher's stopped flag.
function observed(mod, mode) {
  const { addEventListener: add, removeEventListener: remove } = EventTarget.prototype;
  const active = new Map();
  const native = [];
  const tracked = (target, type) => (type === "hashchange" && target === window) ||
    (events.includes(type) && target instanceof Element && target.matches(".todoapp"));
  const capture = options => options === true || options?.capture === true;
  EventTarget.prototype.addEventListener = function(type, fn, options) {
    const result = add.call(this, type, fn, options);
    if (tracked(this, type)) {
      check(!active.has(fn), "duplicate function on another target");
      active.set(fn, [this, type, capture(options)]);
      native.push(["+", type]);
    }
    return result;
  };
  EventTarget.prototype.removeEventListener = function(type, fn, options) {
    const result = remove.call(this, type, fn, options);
    if (tracked(this, type)) {
      const entry = active.get(fn);
      check(entry && entry[0] === this && entry[1] === type && entry[2] === capture(options),
        "wrong native listener removal");
      active.delete(fn);
      native.push(["-", type]);
    }
    return result;
  };
  try {
    const report = history(mod, mode);
    const n = mode === "install" ? 2 : report.added.length;
    equal(native.length, n * 2, "native add/remove count");
    equal(active.size, 0, "native listeners leaked");
    return { ...report, native };
  } finally {
    EventTarget.prototype.addEventListener = add;
    EventTarget.prototype.removeEventListener = remove;
  }
}

equal(Object.keys(shared), ["mount", "unmount"], "public surface");
for (const mode of ["ordinary", "quota", "remove", "install", "missing", "denied", "throw"]) {
  const expected = observed(legacy, mode);
  const actual = observed(shared, mode);
  equal(actual, expected, mode);
}
get("#result").textContent = "REVISED APP ABI PASS";
