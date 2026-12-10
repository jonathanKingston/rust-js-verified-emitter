// Behavioral controls for the existing Lean-generated checked boundary only.
// No new codec/normalizer, Core HostCall, or TodoMVC source admission is implied.
import assert from "node:assert/strict";

export function checkDomStorageBoundary({ dom_read_json, dom_write_json }) {
  const previousStorage = Object.getOwnPropertyDescriptor(
    globalThis,
    "localStorage",
  );
  const parse = JSON.parse;
  const trace = [];
  let stored = null;
  globalThis.localStorage = {
    getItem(key) {
      trace.push(["read", key]);
      return stored;
    },
    setItem(key, value) {
      trace.push(["write", key]);
      stored = value;
    },
  };
  try {
    assert.equal(dom_read_json("test"), null);
    assert.deepEqual(trace.splice(0), [["read", "test"]]);
    stored = "{ invalid JSON";
    assert.equal(dom_read_json("test"), null);
    assert.deepEqual(trace.splice(0), [["read", "test"]]);
    stored = JSON.stringify({ version: 2, next_id: 0, tasks: [] });
    // Schema-valid but semantically invalid snapshots belong to Rust restore.
    assert.deepEqual(dom_read_json("test"), {
      value: { version: 2, next_id: 0, tasks: [] },
    });
    trace.length = 0;
    let coerced = 0;
    assert.throws(
      () =>
        dom_read_json({
          toString() {
            coerced++;
            return "test";
          },
        }),
      TypeError,
    );
    assert.throws(() => dom_read_json("test", "extra"), TypeError);
    assert.throws(() => dom_read_json("\ud800"), TypeError);
    assert.equal(coerced, 0);
    assert.deepEqual(trace, []);

    stored =
      '{"version":-0,"next_id":-0,"tasks":[{"id":-0,"completed":false,"title":"a\\u0000🦀"}]}';
    const signedZero = dom_read_json("test").value;
    assert(Object.is(signedZero.version, -0));
    assert(Object.is(signedZero.next_id, -0));
    assert(Object.is(signedZero.tasks[0].id, -0));
    assert.equal(signedZero.tasks[0].title, "a\u0000🦀");
    stored =
      '{"version":1,"next_id":1,"tasks":[{"id":0,"completed":false,"title":"\\ud800"}]}';
    assert.equal(dom_read_json("test"), null);

    for (const error of [
      new Error("storage unavailable"),
      new TypeError("storage unavailable"),
    ]) {
      localStorage.getItem = () => {
        throw error;
      };
      assert.equal(dom_read_json("test"), null);
    }
    localStorage.getItem = () => "parsed by controlled JSON.parse";
    const getterTrace = [];
    const value = {
      get version() {
        getterTrace.push("version");
        return 1;
      },
      get next_id() {
        getterTrace.push("next_id");
        return 2;
      },
      get tasks() {
        getterTrace.push("tasks");
        return [];
      },
    };
    JSON.parse = () => value;
    assert.equal(
      dom_read_json("test").value,
      value,
      "checked wrapper preserves payload identity",
    );
    assert.deepEqual(getterTrace, [
      "version",
      "next_id",
      "tasks",
      "tasks",
      "tasks",
    ]);
    for (const error of [
      new TypeError("payload getter"),
      new RangeError("payload getter"),
    ]) {
      JSON.parse = () => ({
        get version() {
          throw error;
        },
        next_id: 1,
        tasks: [],
      });
      if (error instanceof TypeError) assert.equal(dom_read_json("test"), null);
      else
        assert.throws(
          () => dom_read_json("test"),
          (caught) => caught === error,
        );
    }
    JSON.parse = parse;
    trace.length = 0;
    assert.throws(
      () => dom_write_json("test", { version: 1, next_id: 1, tasks: Array(1) }),
      TypeError,
    );
    assert.deepEqual(trace, [], "invalid arguments never reach storage");
    localStorage.setItem = () => {
      throw new Error("write unavailable");
    };
    assert.equal(
      dom_write_json("test", { version: 1, next_id: 1, tasks: [] }),
      undefined,
    );
  } finally {
    JSON.parse = parse;
    if (previousStorage)
      Object.defineProperty(globalThis, "localStorage", previousStorage);
    else delete globalThis.localStorage;
  }
}
