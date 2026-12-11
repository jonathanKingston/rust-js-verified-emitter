import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import test from "node:test";
import { stageSharedTodo } from "./todo_shared_browser_fixture.mjs";

async function fixture(t) {
  const root = await mkdtemp(join(tmpdir(), "todo-shared-browser-test-"));
  t.after(() => rm(root, { recursive: true, force: true }));
  const app = join(root, "app");
  const staged = join(root, "staged");
  const output = join(root, "output");
  async function put(base, name, bytes) {
    const path = join(base, name);
    await mkdir(dirname(path), { recursive: true });
    await writeFile(path, bytes);
  }
  for (const name of [
    "browser/todo/test.html", "browser/todo/index.html", "browser/todo/app.css",
    "tools/dom_listener_lifetime_checks.mjs", "node_modules/todomvc-common/base.css",
    "node_modules/todomvc-app-css/index.css",
  ]) await put(app, name, name + "\n");
  for (const name of [
    "todo-dom.llbc", "dom-bindings.json", "todo-shared-llbc/roots.json",
    "dist/dom-checked.mjs", "dist/scalar.mjs", "dist/todo-entry.mjs",
  ]) await put(staged, name, name + "\n");
  for (const generation of ["first", "repeat"]) {
    for (const name of ["todo-dom.mjs", "todo-dom.d.mts"]) {
      await put(staged, `todo-shared-llbc/${generation}/${name}`, name + " shared\n");
    }
  }
  return { app, staged, output, put };
}

test("stages unchanged browser inputs, the exact shared module and its declaration", async t => {
  const { app, staged, output } = await fixture(t);
  await stageSharedTodo(app, staged, output);
  const report = JSON.parse(await readFile(join(output, "build.json"), "utf8"));
  assert.equal(report.complete, true);
  for (const name of ["todo-dom.mjs", "todo-dom.d.mts"]) {
    assert.deepEqual(await readFile(join(output, "dist", name)),
      await readFile(join(staged, "todo-shared-llbc", "first", name)));
  }
  assert.deepEqual(await readFile(join(output, "dist/todo-app.mjs")),
    await readFile(join(staged, "dist/todo-entry.mjs")));
  assert.deepEqual(await readFile(join(output, "dist/dom-checked.mjs")),
    await readFile(join(staged, "dist/dom-checked.mjs")));
  for (const name of ["browser/todo/test.html", "browser/todo/index.html"]) {
    assert.deepEqual(await readFile(join(output, name)), await readFile(join(app, name)));
  }
  assert.equal(Object.keys(report.files).length, 11);
  for (const [name, sha256] of Object.entries(report.files)) {
    assert.equal(createHash("sha256").update(await readFile(join(output, name))).digest("hex"), sha256);
  }
});

for (const name of ["todo-dom.mjs", "todo-dom.d.mts"]) {
  test(`refuses mismatched ${name} before completing the stage`, async t => {
    const { app, staged, output, put } = await fixture(t);
    await put(staged, `todo-shared-llbc/repeat/${name}`, "changed\n");
    await assert.rejects(stageSharedTodo(app, staged, output),
      { message: `Shared TodoMVC ${name} is empty or differs between builds` });
    await assert.rejects(readFile(join(output, "build.json")), { code: "ENOENT" });
  });
}
