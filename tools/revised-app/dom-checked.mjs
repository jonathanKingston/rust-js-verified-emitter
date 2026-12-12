// Test-only instrumentation. Both modules still use the real checked scope.
import * as dom from "../dist/dom-checked.mjs";
export * from "../dist/dom-checked.mjs";

let current;
const traced = new WeakMap();
export function begin(mode) {
  current = { mode, failure: new Error("injected"), trace: [], handlers: [], added: [], removed: [], depth: 0 };
  return current;
}

export function dom_event_function(handler) {
  current.handlers.push(handler);
  if (!traced.has(handler)) {
    traced.set(handler, (app, event) => {
      const index = current.handlers.indexOf(handler);
      current.trace.push(["dispatch", index, current.depth, app === current.app]);
      current.depth++;
      try {
        return handler(app, event);
      } finally {
        current.depth--;
        current.trace.push(["exit", index]);
      }
    });
  }
  return dom.dom_event_function(traced.get(handler));
}
export function dom_add_event_listener(target, kind, id) {
  current.added.push([kind, id]);
  if (current.added.length === 3 && current.mode === "install") throw current.failure;
  return dom.dom_add_event_listener(target, kind, id);
}
export function dom_remove_event_listener(target, kind, id) {
  current.removed.push([kind, id, current.app.listeners.length]);
  if (current.removed.length === 3 && current.mode === "remove") throw current.failure;
  return dom.dom_remove_event_listener(target, kind, id);
}
export function dom_query(handle, selector) {
  current.trace.push(["query", selector]);
  if (current.mode === "missing") return { ok: 0 };
  if (current.mode === "denied") return { err: { name: "SyntaxError" } };
  if (current.mode === "throw") throw current.failure;
  return dom.dom_query(handle, selector);
}
export function dom_storage_set_item(id, key, value) {
  current.trace.push(["save", key, value]);
  if (current.nest) {
    current.nest = false;
    window.dispatchEvent(new Event("hashchange"));
    current.trace.push(["queued"]);
  }
  if (current.mode === "quota") return { err: { name: "QuotaExceededError" } };
  return dom.dom_storage_set_item(id, key, value);
}
export function dom_keyboard_event(event) {
  const result = dom.dom_keyboard_event(event);
  current.trace.push(["cast", result !== 0]);
  return result;
}
export function dom_key(event) {
  const result = dom.dom_key(event);
  current.trace.push(["key", result]);
  return result;
}
export function dom_scroll_into_view_with_options(element, ...options) {
  current.trace.push(["scroll", ...options]);
  return dom.dom_scroll_into_view_with_options(element, ...options);
}
