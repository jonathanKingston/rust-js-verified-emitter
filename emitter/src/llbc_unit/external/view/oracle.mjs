import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

let source = "";
for await (const chunk of process.stdin) source += chunk;
const { test_view: runShared } = await import("data:text/javascript," + encodeURIComponent(source));

const raw = { [Symbol.toPrimitive]() { throw new Error("must not coerce a raw field"); } };
const sentinel = new Error("observable sentinel");
function fixture(trace, { steps, filters, bounds, editing = null }) {
    const note = event => { trace[trace.length] = event; };
    const read = value => {
        if (value === sentinel) throw sentinel;
        return value;
    };
    const rows = steps.map((values, index) => {
        let nextDone = 0;
        return {
            get id() { note("id:" + index); return index === 2 ? raw : index + 100; },
            get done() {
                note("done:" + index);
                assert.ok(nextDone < values.length, "unexpected done read");
                return read(values[nextDone++]);
            },
            get title() { note("title:" + index); return index === 2 ? raw : "row" + index; },
        };
    });
    let capture = 0;
    let selection = 0;
    const model = {
        get tasks() {
            const current = capture++;
            note("tasks:" + current);
            assert.ok(current < bounds.length, "unexpected capture");
            const length = read(bounds[current]);
            return new Proxy([], {
                get(_, field) {
                    note("vector:" + current + ":" + field);
                    if (field !== "length") return rows[field];
                    if (length === "coerce") {
                        return { [Symbol.toPrimitive](hint) {
                            note("coerce:" + current + ":" + hint);
                            return 1;
                        } };
                    }
                    return length;
                },
            });
        },
        get filter() {
            note("filter:" + selection);
            assert.ok(selection < filters.length, "unexpected filter read");
            return read(filters[selection++]);
        },
    };
    let pastGuard = false;
    const app = {
        get model() { return pastGuard ? model : { tasks: [], next_id: 0, filter: 0 }; },
        get editing() {
            if (pastGuard) return editing;
            pastGuard = true;
            return null;
        },
    };
    return { app, model, editing };
}

function execution(run, scenario) {
    const trace = [];
    const fixtureInput = fixture(trace, scenario);
    const originalPush = Array.prototype.push;
    let result;
    let error;
    let resultRows;
    globalThis.observeView = (key, observed) => {
        assert.equal(key, "view");
        assert.equal(result, undefined);
        result = observed;
        trace[trace.length] = "continuation";
    };
    try {
        Array.prototype.push = function (...values) {
            const row = values[0];
            if (values.length === 1 && row && typeof row === "object" && Object.hasOwn(row, "title")) {
                assert.deepEqual(Object.keys(row), ["id", "done", "title"]);
                trace[trace.length] = "push";
                if (resultRows !== undefined) assert.equal(resultRows, this);
                resultRows = this;
                if (scenario.failPush) throw sentinel;
            }
            return Reflect.apply(originalPush, this, values);
        };
        run(fixtureInput);
    } catch (caught) {
        error = caught === sentinel ? sentinel : [caught.name, caught.message];
    } finally {
        Array.prototype.push = originalPush;
    }
    if (result !== undefined && resultRows !== undefined) assert.equal(result.rows, resultRows);
    return { result, error, trace };
}

const shared = ({ app }) => runShared(app);
const cases = [
    {
        steps: [[false, false], [true, true], [false, raw, raw]],
        filters: [0, 91, 2, raw],
        bounds: [3, 3, 3, 3, 3, 3, 3],
        editing: { get value() { throw new Error("View cannot read editing payload"); } },
    },
    { steps: [[false], [true, false, true]], filters: ["2", 1, 2], bounds: [2, 2, 2, 2, 2] },
    { steps: [[true], [false]], filters: [2n, raw, Symbol("tail filter")], bounds: [2, 2, 2, 2, 2] },
    { steps: [], filters: [2], bounds: [0] },
    { steps: [[false, true]], filters: [0, 0], bounds: ["coerce", "coerce", 0] },
    { steps: [[false]], filters: [], bounds: [1, 0] },
    { steps: [[true, sentinel]], filters: [2], bounds: [1, 1] },
    { steps: [[true, true]], filters: [0], bounds: [1, 1], failPush: true },
    { steps: [[true, true]], filters: [0, sentinel], bounds: [1, 1, 1] },
];
const results = cases.map(scenario => execution(shared, scenario));
assert.deepEqual(results[0], {
    result: {
        active: 2,
        total: 3,
        rows: [
            { id: 100, done: false, title: "row0" },
            { id: 101, done: true, title: "row1" },
            { id: raw, done: raw, title: raw },
        ],
        completedFilter: false,
        editingNull: false,
    },
    error: undefined,
    trace: [
        "tasks:0", "vector:0:length", "tasks:1", "vector:1:length", "vector:1:0",
        "done:0", "filter:0", "id:0", "done:0", "title:0", "push",
        "tasks:2", "vector:2:length", "tasks:3", "vector:3:length", "vector:3:1",
        "done:1", "filter:1", "id:1", "done:1", "title:1", "push",
        "tasks:4", "vector:4:length", "tasks:5", "vector:5:length", "vector:5:2",
        "done:2", "filter:2", "done:2", "id:2", "done:2", "title:2", "push",
        "tasks:6", "vector:6:length", "filter:3", "continuation",
    ],
});
assert.equal(results[0].result.rows[2].id, raw);
assert.equal(results[0].result.rows[2].done, raw);
assert.equal(results[0].result.rows[2].title, raw);
assert.deepEqual(results[1].result, {
    active: 1, total: 2, rows: [{ id: 101, done: true, title: "row1" }],
    completedFilter: true, editingNull: true,
});
assert.deepEqual(results[2].result.rows, []);
assert.deepEqual(results[3].result, {
    active: 0, total: 0, rows: [], completedFilter: true, editingNull: true,
});
assert.deepEqual(results[4].trace.slice(0, 7), [
    "tasks:0", "vector:0:length", "coerce:0:number", "tasks:1",
    "vector:1:length", "coerce:1:number", "vector:1:0",
]);
assert.deepEqual(results[5], {
    result: undefined, error: ["Error", "Rust panic"],
    trace: ["tasks:0", "vector:0:length", "tasks:1", "vector:1:length"],
});
assert.deepEqual(results[6].trace.slice(-3), ["done:0", "filter:0", "done:0"]);
assert.equal(results[7].trace.at(-1), "push");
assert.equal(results[8].trace.at(-1), "filter:1");
for (const failed of results.slice(6)) {
    assert.equal(failed.error, sentinel);
    assert.equal(failed.result, undefined);
}

const legacyPath = process.env.LLBC_LIVE_VIEW_TEST_LEGACY;
if (legacyPath) {
    // The historical module differs only by an export alias for its private View.
    // This comparison uses an independent test consumer for the result fields.
    const { scoped_view: view } = await import(pathToFileURL(legacyPath));
    const legacy = ({ model, editing }) => {
        const result = view(model);
        globalThis.observeView("view", {
            active: result.active, total: result.total,
            rows: result.rows, completedFilter: result.filter === 2, editingNull: editing === null,
        });
    };
    for (const [index, scenario] of cases.entries()) {
        assert.deepEqual(results[index], execution(legacy, scenario), "legacy comparison " + index);
    }
}
