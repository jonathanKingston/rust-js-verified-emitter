namespace BrowserPlatform

inductive Receiver where
  | element
  | input
  | htmlElement

def Receiver.source : Receiver → String
  | .element => "element(id)"
  | .input => "input(id)"
  | .htmlElement => "get(id, HTMLElement)"

inductive WebIdlBinding where
  | query
  | text

def WebIdlBinding.source : WebIdlBinding → String
  | .query => "bindQuery(invokeDomMethod, () => document, element, put)"
  | .text => "bindText(writeDomProperty, element)"

/-- Native operations are selected by the same entries that declare the foreign
    signatures. The escape hatch covers storage, listener and cross-realm
    behavior that needs more than a Web IDL member access. -/
inductive Operation where
  | read (receiver : Receiver) (member : String)
  | write (receiver : Receiver) (member value : String)
  | method (receiver : Receiver) (member : String) (args : List String)
  | expression (source : String)
  | statements (source : String)
  | webIdl (binding : WebIdlBinding)

def render (params : List String) (returnsValue : Bool) (operation : Operation) : String :=
  match operation with
  | .webIdl binding => binding.source
  | _ =>
    let body := match operation with
      | .statements body => body
      | _ =>
        let expr := match operation with
          | .read receiver member => s!"{receiver.source}.{member}"
          | .write receiver member value => s!"{receiver.source}.{member} = {value}"
          | .method receiver member args =>
            s!"{receiver.source}.{member}({String.intercalate ", " args})"
          | .expression source => source
          | _ => ""
        (if returnsValue then "  return " else "  ") ++ expr ++ ";"
    s!"({String.intercalate ", " params}) => " ++ "{\n" ++ body ++ "\n}"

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

function invokeDomMethod(receiver, member, argument) {
  return receiver[member](argument);
}

function writeDomProperty(receiver, member, value) {
  receiver[member] = value;
}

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

"#

end BrowserPlatform
