namespace BrowserPlatform

/-- The generated host supplies js-dom operations. Storage callbacks have a
    separate application-specific ABI. -/
inductive Operation where
  | generated
  | statements (params : List String) (source : String)

def render (name : String) (operation : Operation) : String :=
  match operation with
  | .generated => s!"generatedDom.{name}"
  | .statements params body => s!"({String.intercalate ", " params}) => " ++ "{\n" ++ body ++ "\n}"

-- Shared machinery for scoped handles and listener dispatch. Browser behavior
-- and the underlying JS implementation of this runtime are trusted by Lean.
def runtime := r#"let frame;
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

// A throwing member reports a DOMException to Rust as `{ err: { name } }`.
// Other errors, such as a stale or wrong-kind handle, still propagate.
function attemptDom(lift, operation, ...args) {
  try {
    return { ok: lift(operation(...args)) };
  } catch (error) {
    if (error instanceof DOMException) return { err: { name: error.name } };
    throw error;
  }
}

function invokeDomMethod(receiver, member, ...args) {
  return receiver[member](...args);
}

function writeDomProperty(receiver, member, value) {
  receiver[member] = value;
}

// Web IDL accessors perform native brand checks across browser realms.
function eventProperty(id, prototype, property) {
  const { get } = Object.getOwnPropertyDescriptor(prototype, property);
  return get.call(frame?.values.get(id));
}

function registerListener(id, kind, action, add, remove) {
  const { scope } = frame;
  const target = id === 0 ? window : element(id);
  const listener = scope.nextListener++;
  if (listener > 0xffffffff) throw new RangeError("DOM listener handle exhausted");
  const dispatch = event => scope.dispatch(action, event);
  target[add](kind, dispatch);
  scope.listeners.set(listener, () => target[remove](kind, dispatch));
  return listener;
}

function removeListener(id) {
  const { listeners } = frame.scope;
  listeners.get(id)?.();
  listeners.delete(id);
}

// Event subinterfaces Rust may narrow an event handle to, each with an
// attribute whose native getter brand-checks the event. Unlike `instanceof`,
// the brand check also accepts events made in another browser realm.
// The interfaces are looked up on use, so this module still loads outside a browser.
const eventBrands = { KeyboardEvent: "key", MouseEvent: "button" };

function eventCast(id, name) {
  if (!Object.hasOwn(eventBrands, name)) throw new TypeError(`Unknown event interface ${name}`);
  const { prototype } = globalThis[name];
  const property = eventBrands[name];
  // A stale or non-event handle is a caller bug, not a failed narrowing.
  eventProperty(id, Event.prototype, "type");
  try {
    eventProperty(id, prototype, property);
    return id;
  } catch (error) {
    if (error instanceof TypeError) return 0;
    throw error;
  }
}

const capabilities = {
  documentRoot: () => document,
  windowRoot: () => window,
  queryRoot: id => id === 0 ? document : element(id),
  element,
  htmlElement: id => get(id, HTMLElement),
  input,
  tokenList: id => get(id, DOMTokenList),
  storage: id => get(id, Storage),
  nodeList: id => get(id, NodeList),
  htmlCollection: id => get(id, HTMLCollection),
  domRect: id => get(id, DOMRect),
  invoke: invokeDomMethod,
  read: (receiver, member) => receiver[member],
  write: writeDomProperty,
  put,
  // js-dom has no Node handle, so a collection item reaches Rust only as an Element.
  putElement: value => put(value instanceof Element ? value : null),
  stringify: value => String(value),
  number: value => Number(value),
  // ECMAScript ToInt32, as when a JavaScript number becomes a Wasm i32.
  int32: value => value | 0,
  optional: value => value === null ? null : { value },
  // Web IDL converts a value to boolean with ECMAScript ToBoolean.
  truthy: value => Boolean(value),
  same: value => value,
  ignore: () => undefined,
  attempt: attemptDom,
  eventClosest: (id, selector, targetMember, closestMember) => {
    const target = eventProperty(id, Event.prototype, targetMember);
    return target instanceof Element ? target[closestMember](selector) : null;
  },
  keyboardRead: (id, member) => eventProperty(id, KeyboardEvent.prototype, member),
  mouseRead: (id, member) => eventProperty(id, MouseEvent.prototype, member),
  // Narrowing keeps the event's handle, so the narrowed view shares its scope.
  eventCast,
  eventRead: (id, member) => eventProperty(id, Event.prototype, member),
  eventElement: (id, member) => {
    const target = eventProperty(id, Event.prototype, member);
    return target instanceof Element ? target : null;
  },
  eventMethod: (id, member) => Event.prototype[member].call(frame?.values.get(id)),
  listen: registerListener,
  unlisten: removeListener,
};
const generatedDom = Object.create(null);
bindDom(name => capabilities[name], (name, operation) => { generatedDom[name] = operation; });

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

"#

end BrowserPlatform
