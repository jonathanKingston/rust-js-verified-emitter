// Shared host operations for LLBC-emitted browser modules.
let frame;
let nextHandle = 1;

function scopeCall(scope, callback, event) {
  const previous = frame;
  frame = { scope, values: new Map() };
  try {
    return event ? callback(put(event)) : callback();
  } finally {
    frame = previous;
  }
}

function put(value) {
  if (value == null) return 0;
  if (nextHandle > 0xffffffff) throw new RangeError("DOM handle exhausted");
  const handle = nextHandle++;
  frame.values.set(handle, value);
  return handle;
}

function get(id, kind) {
  const value = frame?.values.get(id);
  if (!(value instanceof kind)) throw new TypeError(`Invalid DOM handle: expected ${kind.name}`);
  return value;
}

const element = id => get(id, Element);
const input = id => get(id, HTMLInputElement);
// Web IDL accessors perform native brand checks across browser realms.
function eventProperty(id, prototype, property) {
  const { get } = Object.getOwnPropertyDescriptor(prototype, property);
  return get.call(frame?.values.get(id));
}

export function start(mount, onEvent, unmount) {
  const pending = [];
  let busy = true;
  let stopped = false;
  let app;
  const scope = {
    listeners: new Map(),
    nextListener: 1,
    dispatch(action, event) {
      if (stopped) return;
      pending.push([action, event]);
      drain();
    },
  };

  function drain() {
    if (busy) return;
    busy = true;
    try {
      while (pending.length) {
        const [action, event] = pending.shift();
        scopeCall(scope, id => onEvent(app, action, id), event);
      }
    } finally {
      pending.length = 0;
      busy = false;
    }
  }

  function dispose() {
    for (const detach of scope.listeners.values()) detach();
    scope.listeners.clear();
  }

  try {
    app = scopeCall(scope, mount);
    busy = false;
    drain();
  } catch (error) {
    stopped = true;
    dispose();
    throw error;
  }

  return function stop() {
    if (stopped) return;
    stopped = true;
    try {
      scopeCall(scope, () => unmount(app));
    } finally {
      dispose();
    }
  };
}

export function dom_query(root, selector) {
  return put((root === 0 ? document : element(root)).querySelector(selector));
}
export function dom_create(tag) {
  return put(document.createElement(tag));
}
export function dom_closest(id, selector) {
  const target = eventProperty(id, Event.prototype, "target");
  return put(target instanceof Element ? target.closest(selector) : null);
}
export function dom_html(id, html) {
  element(id).innerHTML = html;
}
export function dom_text(id, text) {
  element(id).textContent = text;
}
export function dom_number_text(id, number) {
  dom_text(id, String(number));
}
export function dom_append(parent, child) {
  element(parent).append(element(child));
}
export function dom_insert_before(parent, child, next) {
  element(parent).insertBefore(element(child), element(next));
}
export function dom_first_child(id) {
  return put(element(id).firstElementChild);
}
export function dom_next_sibling(id) {
  return put(element(id).nextElementSibling);
}
export function dom_remove(id) {
  element(id).remove();
}
export function dom_attribute(id, name, value) {
  element(id).setAttribute(name, value);
}
export function dom_id(id, value) {
  element(id).setAttribute("data-id", String(value));
}
export function dom_get_id(id) {
  return Number(element(id).getAttribute("data-id"));
}
export function dom_hidden(id, value) {
  get(id, HTMLElement).hidden = value;
}
export function dom_checked(id) {
  return input(id).checked;
}
export function dom_set_checked(id, value) {
  input(id).checked = value;
}
export function dom_value(id) {
  return input(id).value;
}
export function dom_set_value(id, value) {
  input(id).value = value;
}
export function dom_focus(id) {
  get(id, HTMLElement).focus();
}
export function dom_key(id) {
  return eventProperty(id, KeyboardEvent.prototype, "key");
}
export function dom_prevent_default(id) {
  Event.prototype.preventDefault.call(frame?.values.get(id));
}
export function dom_hash() {
  return window.location.hash;
}
export function dom_text_eq(left, right) {
  return left === right;
}
export function dom_listen(id, kind, action) {
  const { scope } = frame;
  const target = id === 0 ? window : element(id);
  const listener = scope.nextListener++;
  if (listener > 0xffffffff) throw new RangeError("DOM listener handle exhausted");
  const dispatch = event => scope.dispatch(action, event);
  target.addEventListener(kind, dispatch);
  scope.listeners.set(listener, () => target.removeEventListener(kind, dispatch));
  return listener;
}
export function dom_unlisten(id) {
  const { listeners } = frame.scope;
  listeners.get(id)?.();
  listeners.delete(id);
}
export function dom_read_json(key) {
  try {
    const json = localStorage.getItem(key);
    return json === null ? null : { value: JSON.parse(json) };
  } catch {
    return null;
  }
}
export function dom_write_json(key, value) {
  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch {
    // Unavailable browser storage does not stop the application.
  }
}
