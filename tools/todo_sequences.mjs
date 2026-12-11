// Independent behavior oracle plus native Rust replay for every emitted profile.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const api = await import(pathToFileURL(process.argv[3]));
// ECMAScript trim also removes BOM; Rust trim uses Unicode White_Space instead.
const trim = text => text.replace(/^\p{White_Space}+|\p{White_Space}+$/gu, "");
const titles = ["", "  ", "\u0085", "\ufeffkeep BOM", "  café 🦀  ",
  "<script>alert(1)</script>", "界".repeat(201), "\u2003task\u2029", "a\u0000b"];
let observations = 0;

for (const seed of [1, 0x12345678, 0xdeadbeef, 0xffffffff]) {
  let random = seed;
  const next = () => (random = (Math.imul(random, 1664525) + 1013904223) >>> 0);
  let model = api.new_model();
  const expected = { tasks: [], next_id: 1, filter: 0 };
  const actions = [];
  const output = [];
  // Ensure adjacent removals, both bulk directions, each filter and restore occur
  // even if a future edit changes the seeded action distribution.
  const prefix = [[0, 0, "A"], [0, 0, "B"], [0, 0, "C"], [1, 1, ""],
    [1, 2, ""], [7, 0, ""], [6, 1, ""], [6, 1, ""], [6, 0, ""],
    [3, 1, ""], [3, 2, ""], [4, 0, ""], [5, 3, " "], [3, 99, ""]];

  for (let step = 0; step < 600; step++) {
    const action = prefix[step] ?? [
      [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 99][next() % 11],
      next() % 3 === 0 ? next() % 5 :
        (expected.tasks.length ? expected.tasks[next() % expected.tasks.length].id : 99),
      titles[next() % titles.length],
    ];
    const [code, id, input] = action;
    actions.push(action);
    const context = `seed=${seed} step=${step} action=${JSON.stringify(action)}`;
    const beforeView = api.view(model);
    const beforeSnapshot = api.snapshot(model);
    const retained = structuredClone({ page: beforeView, saved: beforeSnapshot });
    const title = trim(input);
    let changed = false;
    const task = expected.tasks.find(task => task.id === id);
    switch (code) {
      case 0:
        if (title) {
          expected.tasks.push({ id: expected.next_id++, done: false, title });
          changed = true;
        }
        break;
      case 1:
        if (task) { task.done = !task.done; changed = true; }
        break;
      case 2:
        if (task) { expected.tasks = expected.tasks.filter(task => task.id !== id); changed = true; }
        break;
      case 3:
        if (id <= 2) expected.filter = id;
        break;
      case 4:
        expected.filter = 0;
        break;
      case 5:
        if (task) {
          if (title) task.title = title;
          else expected.tasks = expected.tasks.filter(task => task.id !== id);
          changed = true;
        }
        break;
      case 6:
        changed = expected.tasks.some(task => task.done !== (id === 1));
        expected.tasks = expected.tasks.map(task => ({ ...task, done: id === 1 }));
        break;
      case 7:
        changed = expected.tasks.some(task => task.done);
        expected.tasks = expected.tasks.filter(task => !task.done);
        break;
    }
    let actual;
    if (code === 4) {
      const saved = api.snapshot(model);
      const text = api.encode(saved);
      assert.equal(text, JSON.stringify(saved), context);
      model = api.restore(api.decode(text).value);
      actual = false;
    } else if (code === 5) actual = api.edit(model, id, input);
    else if (code === 6) actual = api.set_all(model, id === 1);
    else if (code === 7) actual = api.clear_completed(model);
    else actual = api.dispatch(model, code, id, input);
    assert.equal(actual, changed, context);
    const page = api.view(model);
    assert.deepEqual(page, {
      rows: expected.tasks.filter(task => expected.filter === 0 || task.done === (expected.filter === 2)),
      active: expected.tasks.filter(task => !task.done).length,
      total: expected.tasks.length,
      filter: expected.filter,
    }, context);
    assert.deepEqual(api.snapshot(model), {
      version: 1, next_id: expected.next_id,
      tasks: expected.tasks.map(({ id, done, title }) => ({ id, completed: done, title })),
    }, context);
    assert.deepEqual({ page: beforeView, saved: beforeSnapshot }, retained, `${context} copy isolation`);
    output.push(`${actual} ${page.active} ${page.total} ${page.filter}\n` +
      page.rows.map(row => `${row.id} ${row.done} ${Buffer.from(row.title).toString("hex")}\n`).join(""));
    observations++;
  }
  const native = execFileSync(process.argv[2], {
    input: actions.map(action => action.join("\t") + "\n").join(""),
    encoding: "utf8", maxBuffer: 16 * 1024 * 1024,
  });
  assert.equal(output.join(""), native, `native replay seed=${seed}`);
}
console.log(`Todo sequences passed ${observations} steps against independent behavior and native Rust oracles.`);
