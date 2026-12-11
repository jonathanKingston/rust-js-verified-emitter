import { unmount } from "/dist/todo-dom.mjs";
import { dom_listen, dom_query, start } from "/dist/dom-checked.mjs";

const result = document.querySelector("#result");
const evidence = document.querySelector("#evidence");
const target = document.querySelector("#test-target");
const assert = (condition, message) => { if (!condition) throw new Error(message); };
const detach = target.removeEventListener;
const marker = new Error("first host detach");
const firstKind = "host-throw-first";
const secondKind = "host-throw-second";
let app;
let deliveries = 0;
let unmounts = 0;
const trace = [];
const tasks = [{id: 3, done: true, title: "retained"}];
const model = {tasks, next_id: 4, filter: 2};
const editing = {value: 3};
const listeners = [];
let second;

try {
  const stop = start(() => {
    const id = dom_query(0, "#test-target");
    listeners.push({raw: dom_listen(id, firstKind, 0)});
    second = {raw: dom_listen(id, secondKind, 0)};
    listeners.push(second);
    app = {model, editing, listeners};
    return app;
  }, () => { deliveries++; }, current => {
    assert(current === app, "stop must pass the original App");
    unmounts++;
    unmount(current);
  });
  target.removeEventListener = function (kind, ...rest) {
    trace.push({kind, remaining: listeners.map(listener => listener.raw)});
    if (trace.length === 1) {
      assert(kind === firstKind, "host must receive the first listener first");
      assert(listeners.length === 1 && listeners[0] === second,
        "first listener must be removed before the host call");
      throw marker;
    }
    return detach.call(this, kind, ...rest);
  };
  let thrown;
  try { stop(); } catch (error) { thrown = error; }
  assert(thrown === marker, "stop must preserve the original host exception");
  assert(app.model === model && app.model.tasks === tasks && app.editing === editing &&
    app.listeners === listeners, "unmount must preserve caller-owned aliases");
  assert(listeners.length === 1 && listeners[0] === second,
    "remaining listener must survive source failure");
  assert(trace.length === 3 && trace[1].kind === firstKind && trace[2].kind === secondKind &&
    trace.every(row => row.remaining.length === 1 && row.remaining[0] === second.raw),
    "finally must detach both listeners without draining the remaining array entry");
  stop();
  assert(trace.length === 3 && unmounts === 1, "repeated stop must be inert");
  for (const kind of [firstKind, secondKind]) target.dispatchEvent(new Event(kind));
  assert(deliveries === 0, "stopped listeners must not deliver events");
  evidence.textContent = JSON.stringify({trace, unmounts, deliveries, remaining: listeners.map(listener => listener.raw)});
  result.textContent = "UNMOUNT HOST THROW PASS";
} catch (error) {
  result.textContent = error.stack;
} finally {
  delete target.removeEventListener;
}
