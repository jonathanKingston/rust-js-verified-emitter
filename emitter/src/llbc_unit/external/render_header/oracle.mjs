import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

let source = "";
for await (const chunk of process.stdin) source += chunk;
const { test_header: header } = await import("data:text/javascript," + encodeURIComponent(source));
const sentinel = new Error("first-child host sentinel");
const rawFilter = { [Symbol.toPrimitive]() { throw new Error("must not coerce the selector"); } };

function fixture(selected, editing) {
    let pastGuard = false;
    return {
        get model() { return pastGuard ? { filter: selected } : { tasks: [], next_id: 0, filter: 0 }; },
        get editing() {
            if (pastGuard) return editing;
            pastGuard = true;
            return null;
        },
    };
}

function capture(run, fail, child = 0) {
    let nextId = 1;
    const trace = [];
    const handoffs = [];
    globalThis.probe = (name, ...args) => {
        if (name === "rows_consumer") {
            handoffs.push(args);
            return;
        }
        trace.push([name, ...args]);
        if (name === "dom_query") {
            if (fail === "query") return 0;
            return nextId++;
        }
        if (name === "dom_first_child") {
            if (fail === "child") throw sentinel;
            return child;
        }
    };
    let error;
    try {
        run();
    } catch (caught) {
        error = caught === sentinel ? sentinel : [caught.name, caught.message];
    }
    return { trace, error, handoffs };
}

const cases = [
    { active: 0, tasks: [], selected: 0 },
    { active: 1, tasks: [{ id: 0, done: false, title: "filtered" }], selected: 2 },
    { active: 0, tasks: [{ id: 0, done: true, title: "filtered" }], selected: 1 },
    { active: 0, tasks: [], selected: rawFilter },
    { active: 0, tasks: [], selected: 0, fail: "query" },
    { active: 0, tasks: [], selected: 0, fail: "child" },
];

function expected(total, active, filter) {
    const trace = [
        ["dom_query", 0, "#main"], ["dom_hidden", 1, total === 0],
        ["dom_query", 0, "#footer"], ["dom_hidden", 2, total === 0],
        ["dom_query", 0, ".clear-completed"], ["dom_hidden", 3, active === total],
        ["dom_query", 0, ".toggle-all"], ["dom_set_checked", 4, total !== 0 && active === 0],
        ["dom_query", 0, ".todo-count strong"], ["dom_number_text", 5, active],
        ["dom_query", 0, ".todo-count span"], ["dom_text", 6, active === 1 ? " item left" : " items left"],
    ];
    for (const [tag, suffix] of ["", "active", "completed"].entries()) {
        trace.push(
            ["dom_query", 0, "a[href='#/" + suffix + "']"],
            ["dom_attribute", 7 + tag, "class", filter === tag ? "selected" : ""],
            ["dom_attribute", 7 + tag, "aria-current", filter === tag ? "page" : "false"],
        );
    }
    trace.push(["dom_query", 0, ".todo-list"], ["dom_first_child", 10]);
    return trace;
}

const shared = cases.map(({ active, tasks, selected, fail }) =>
    capture(() => header(fixture(selected, null), active, tasks.length), fail));
for (const [index, { active, tasks, selected }] of cases.slice(0, 4).entries()) {
    assert.deepEqual(shared[index], {
        trace: expected(tasks.length, active, selected),
        error: undefined,
        handoffs: [[10, 0, true, false]],
    });
}
assert.deepEqual(shared[4], { trace: [["dom_query", 0, "#main"]], error: ["Error", "Rust panic"], handoffs: [] });
assert.deepEqual(shared[5].trace, expected(0, 0, 0));
assert.equal(shared[5].error, sentinel);
assert.deepEqual(shared[5].handoffs, []);

const observedEditing = { get value() { throw new Error("header must not inspect editing"); } };
const someChild = capture(() => header(fixture(0, observedEditing), 0, 0), undefined, 24);
assert.deepEqual(someChild, { trace: expected(0, 0, 0), error: undefined, handoffs: [[10, 24, false, false]] });

const legacyPath = process.env.LLBC_RENDER_HEADER_LEGACY;
if (legacyPath) {
    const { scopedRender } = await import(pathToFileURL(legacyPath));
    for (const [index, { tasks, selected, fail }] of cases.entries()) {
        const legacy = capture(() => scopedRender({ tasks, filter: selected }, null), fail);
        assert.deepEqual(shared[index].trace, legacy.trace, "legacy trace " + index);
        assert.deepEqual(shared[index].error, legacy.error, "legacy failure " + index);
        if (legacy.error === sentinel) assert.equal(shared[index].error, sentinel);
    }
}
