// Controls for the generated scoped listener runtime, not Core lowering.
export function checkDomListenerLifetime(
  { start, dom_query, dom_event_function, dom_add_event_listener },
  target,
) {
  const equal = (actual, expected) => {
    if (!Object.is(actual, expected))
      throw Error(`Listener control: ${actual} != ${expected}`);
  };
  // Throwing members return Rust's Result<T, DomError> as `{ ok }`.
  const ok = (result) => {
    equal(JSON.stringify(Object.keys(result)), '["ok"]');
    return result.ok;
  };
  const app_root = () => ok(dom_query(0, "#app"));
  const listen = (type, handler) =>
    ok(dom_add_event_listener(app_root(), type, dom_event_function(handler).raw));
  const traces = [];
  const app = { tag: "same owned application" };
  let mounted = false;
  const failure = new Error("intentional unmount failure");
  const stop = start(
    () => {
      listen("typed-host-queued", (state) => {
        equal(mounted, true);
        equal(state, app);
        traces.push("event");
      });
      target.dispatchEvent(new Event("typed-host-queued"));
      equal(traces.length, 0); // The event is queued while mount owns the frame.
      mounted = true;
      return app;
    },
    (state) => {
      equal(state, app);
      traces.push("unmount");
      throw failure;
    },
  );
  equal(traces.join(","), "event");
  let caught;
  try {
    stop();
  } catch (error) {
    caught = error;
  }
  equal(caught, failure);
  equal(traces.join(","), "event,unmount");
  stop(); // Stopping twice never repeats unmount, even after it threw.
  target.dispatchEvent(new Event("typed-host-queued"));
  equal(traces.join(","), "event,unmount"); // finally disposed every listener.

  let first = 0;
  let second = 0;
  const stopFirst = start(() => listen("typed-host-isolated", () => { first++; }), () => {});
  const stopSecond = start(() => listen("typed-host-isolated", () => { second++; }), () => {});
  try {
    target.dispatchEvent(new Event("typed-host-isolated"));
    equal(first, 1);
    equal(second, 1);
    stopFirst();
    target.dispatchEvent(new Event("typed-host-isolated"));
    equal(first, 1);
    equal(second, 2);
  } finally {
    stopFirst();
    stopSecond();
  }
  target.dispatchEvent(new Event("typed-host-isolated"));
  equal(first, 1);
  equal(second, 2);
}
