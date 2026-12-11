// Controls for the existing generated scoped listener runtime, not Core lowering.
export function checkDomListenerLifetime(
  { start, dom_query, dom_listen },
  target,
) {
  const equal = (actual, expected) => {
    if (!Object.is(actual, expected))
      throw Error(`Listener control: ${actual} != ${expected}`);
  };
  const queryTarget = () => {
    const result = dom_query(0, "#app");
    equal(Object.keys(result).join(","), "ok");
    const handle = result.ok;
    equal(Number.isInteger(handle) && handle > 0 && handle <= 0xffffffff, true);
    return handle;
  };
  const traces = [];
  const app = { tag: "same owned application" };
  let mounted = false;
  const failure = new Error("intentional unmount failure");
  const stop = start(
    () => {
      dom_listen(queryTarget(), "typed-host-queued", 19);
      target.dispatchEvent(new Event("typed-host-queued"));
      equal(traces.length, 0); // The event is queued while mount owns the frame.
      mounted = true;
      return app;
    },
    (state, action) => {
      equal(mounted, true);
      equal(state, app);
      traces.push(action);
    },
    (state) => {
      equal(state, app);
      traces.push("unmount");
      throw failure;
    },
  );
  equal(traces.join(","), "19");
  let caught;
  try {
    stop();
  } catch (error) {
    caught = error;
  }
  equal(caught, failure);
  equal(traces.join(","), "19,unmount");
  stop(); // Stopping twice never repeats unmount, even after it threw.
  target.dispatchEvent(new Event("typed-host-queued"));
  equal(traces.join(","), "19,unmount"); // finally disposed every listener.

  let first = 0;
  let second = 0;
  const listen = (action) =>
    dom_listen(queryTarget(), "typed-host-isolated", action);
  const stopFirst = start(
    () => listen(1),
    () => {
      first++;
    },
    () => {},
  );
  const stopSecond = start(
    () => listen(2),
    () => {
      second++;
    },
    () => {},
  );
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
