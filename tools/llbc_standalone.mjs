// Fresh, ordinary standalone Charon inputs only. The browser has distinct capabilities.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const [compiler, input, reference, native, tsc] = process.argv.slice(2);
assert(tsc, "usage: node tools/llbc_standalone.mjs EMITTER LLBC LEGACY_MJS NATIVE TSC");
const dir = mkdtempSync(join(tmpdir(), "llbc-standalone-"));
const file = name => join(dir, name);
function json(name, value) {
  const path = file(name);
  writeFileSync(path, JSON.stringify(value), { flag: "wx" });
  return path;
}
const policy = json("empty.json", { imports: {}, host_signatures: {} });
const external = ["--host-bindings", policy, "--wire-views", "--external-views"];
const source = readFileSync(input);
const legacy = await import(pathToFileURL(reference));
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
let refusals = 0;
function emit(label, roots, { flags = external, llbc = input, refusal, names = roots } = {}) {
  const manifest = json(label + ".json", { roots, boundary: "checked_rust_scalars",
    exports: names.map((name, i) => ({ name, function: i })) });
  const js = file(label + ".mjs"), types = file(label + ".d.mts");
  const result = spawnSync(compiler, ["llbc", llbc, manifest, js, ...flags],
    { encoding: "utf8", timeout: 60000 });
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  assert.equal(result.status, refusal ? 1 : 0, label + " " + result.stderr);
  assert.equal(result.stdout, "");
  assert.equal(result.stderr, refusal ? "scalar unit refused: " + refusal + "\n" : "", label);
  if (refusal) {
    assert(!existsSync(js) && !existsSync(types));
    refusals++;
    return;
  }
  assert.doesNotMatch(readFileSync(js, "utf8"), /\bimport\b/);
  return { js, types };
}

const roots = ["new_model", "dispatch", "edit", "set_all", "clear_completed", "view", "snapshot", "restore"];
emit("ordinary", roots, { flags: [], refusal: "storage plan refuses public or returned references" });
const candidate = emit("live", roots);
const repeated = emit("repeat", roots);
for (const part of ["js", "types"])
  assert.deepEqual(readFileSync(candidate[part]), readFileSync(repeated[part]));
const api = await import(pathToFileURL(candidate.js));
assert.deepEqual(Object.keys(api).sort(), [...roots].sort());
const single = await import(pathToFileURL(emit("renamed", ["edit"], { names: ["replace"] }).js));
const consumer = ['type Check<A, B extends A> = B;'];
for (const root of roots) {
  const before = 'typeof import(' + JSON.stringify(reference) + ').' + root;
  const after = 'typeof import("./live.mjs").' + root;
  consumer.push('type A' + root + ' = Check<' + before + ', ' + after + '>;',
    'type B' + root + ' = Check<' + after + ', ' + before + '>;');
}
consumer.push('import { edit, new_model } from "./live.mjs";',
  '// @ts-expect-error numeric text', 'edit(new_model(), 1, 42);',
  '// @ts-expect-error boxed input', 'edit(new_model(), 1, new String("x"));');
writeFileSync(file("consumer.mts"), consumer.join("\n"));
execFileSync(tsc, ["--strict", "--noEmit", "--target", "ES2022", "--module", "NodeNext",
  file("consumer.mts")], { stdio: "inherit" });

// Distinct mutable rows must survive, even with duplicate object identities.
for (const filter of [0, 1, 2]) {
  for (const done of [true, false]) {
    const row = { id: 7, done, title: "原🦀" };
    const model = { tasks: [row, row], next_id: 8, filter };
    const view = api.view(model), saved = api.snapshot(model);
    assert.deepEqual(view, legacy.view(model));
    assert.deepEqual(saved, legacy.snapshot(model));
    assert.notEqual(saved.tasks[0], saved.tasks[1]);
    assert.notEqual(saved.tasks[0], row);
    if (view.rows.length) {
      assert.notEqual(view.rows[0], view.rows[1]);
      assert.notEqual(view.rows[0], row);
    }
    const retained = structuredClone([view, saved]);
    api.edit(model, 7, "next");
    api.set_all(model, true);
    api.clear_completed(model);
    assert.deepEqual([view, saved], retained);
  }
}
function observe(read, failure) {
  let captures = 0, reads = 0, error;
  const trace = [], fault = {};
  const row = {
    get id() { trace.push("id"); return 1; },
    get done() { trace.push("done"); return reads++ === 0; },
    get title() { trace.push("title"); if (failure) throw fault; return "x"; },
  };
  const model = {
    get tasks() { trace.push("tasks"); return ++captures === 1 ? [] : [row]; },
    get filter() { trace.push("filter"); return 1; },
    get next_id() { trace.push("next"); return 2; },
  };
  let result;
  try { result = read(model); } catch (caught) { error = caught; }
  assert.equal(error, failure ? fault : undefined);
  return { trace, result };
}
for (const root of ["view", "snapshot"]) {
  for (const failure of [false, true])
    assert.deepEqual(observe(api[root], failure), observe(legacy[root], failure));
  // A different, malformed value may be observed after the entry guard.
  // Never publish an opaque getter result as an owned Rust String.
  let reads = 0;
  assert.throws(() => api[root]({ next_id: 1, filter: 0, get tasks() {
    return reads++ === 0 ? [] : [{ id: 1, done: false, title: {} }];
  } }), TypeError);
}

function replayRestore(restore, mode) {
  const trace = [], fault = {};
  let captures = 0, result, error;
  const watch = value => new Proxy(value, { get(object, key) {
    trace.push(key);
    return object[key];
  } });
  const first = watch({ id: 1, completed: true, title: "  🦀  " });
  const later = watch({ id: mode === "duplicate" ? 1 : 2, completed: false,
    get title() { if (mode === "late" && captures > 1) throw fault; return "👾"; } });
  const data = watch({ version: mode === "old" ? 0 : 1, next_id: 3, get tasks() {
    if (++captures === 3 && mode === "short") return watch([]);
    return watch([first, later]);
  } });
  try { result = restore(data); } catch (caught) { error = caught; }
  if (mode === "late") assert.equal(error, fault);
  else if (mode === "short") assert.equal(error?.message, "Rust panic");
  else assert.equal(error, undefined);
  first.title = "changed";
  if (mode === "ok") assert.equal(result.tasks[0].title, "🦀");
  return { result, trace };
}
for (const mode of ["ok", "old", "duplicate", "short", "late"])
  assert.deepEqual(replayRestore(api.restore, mode), replayRestore(legacy.restore, mode));

for (const program of ["tools/todo.mjs", "tools/todo_sequences.mjs"])
  execFileSync(process.execPath, [program, native, candidate.js], { stdio: "inherit" });

function actionTrace(dispatch, mode) {
  let next = 1, reads = 0, captures = 0, flag = false, selected = 0;
  const log = [], fault = {}, tasks = [];
  let error, result;
  const row = { get id() { log.push("id"); return 1; },
    get done() { log.push("get"); return false; } };
  const target = { set done(v) { log.push("set"); flag = v; throw fault; } };
  const model = {
    get tasks() {
      log.push("capture");
      if (mode === "toggle") return ++captures === 1 ? [] : [captures === 5 ? target : row];
      return tasks;
    },
    get next_id() {
      log.push("next");
      if (++reads === 6 && mode === "overflow") return 0xffffffff;
      return next;
    },
    set next_id(value) { log.push("write"); next = value; throw fault; },
    get filter() { log.push("filter"); return 0; },
    set filter(value) { log.push("select"); selected = value; throw fault; },
  };
  const action = { toggle: 1, filter: 3, unknown: 0xffffffff }[mode] ?? 0;
  try { result = dispatch(model, action, 1, " 🦀 "); } catch (e) { error = e; }
  if (mode === "overflow") assert.equal(error?.message, "Rust panic");
  else if (mode === "unknown") assert.equal(result, false);
  else assert.equal(error, fault);
  if (action === 0) assert.equal(tasks.length, 1);
  if (mode === "toggle") assert(flag);
  if (mode === "filter") assert.equal(selected, 1);
  return { result, tasks, log, flag, selected, next };
}
for (const mode of ["toggle", "overflow", "write", "filter", "unknown"])
  assert.deepEqual(actionTrace(api.dispatch, mode), actionTrace(legacy.dispatch, mode));
for (const dispatch of [legacy.dispatch, api.dispatch]) {
  const trap = { valueOf() { assert.fail("coercion"); }, toString() { assert.fail("coercion"); } };
  for (const args of [[trap, 1, ""], [0, trap, ""], [0, 1, trap], [99, 0, "\ud800"]]) {
    const model = api.new_model();
    assert.throws(() => dispatch(model, ...args), args[0] === trap || args[1] === trap ? RangeError : TypeError);
    assert.equal(model.tasks.length, 0);
  }
}

const edit = [legacy.edit, api.edit, single.replace];
let histories = 0;
for (const value of [" \u0085", "\ufeff", " é🦀\u2003", "nul\0e\u0301", "界".repeat(201)]) {
  for (const id of [0, 1, 2, 3, 0xffffffff]) {
    const actions = [[0, 0, "a"], [0, 0, "b"], [5, id, value], [5, 1, "  "], [5, 2, " z "]];
    const oracle = execFileSync(native, [], {
      input: actions.map(a => a.join("\t") + "\n").join(""), encoding: "utf8",
    });
    for (const replace of edit) {
      const model = api.new_model(), alias = model.tasks;
      let output = "";
      for (const [code, id, text] of actions) {
        const before = [...alias];
        const changed = code === 0 ? !!alias.push({ id: model.next_id++, done: false, title: text })
          : replace(model, id, text);
        assert.equal(model.tasks, alias);
        if (code === 5) for (const row of alias) assert(before.includes(row));
        output += [changed, alias.length, alias.length, 0].join(" ") + "\n";
        for (const row of alias)
          output += [row.id, row.done, Buffer.from(row.title).toString("hex")].join(" ") + "\n";
      }
      assert.equal(output, oracle);
    }
    histories++;
  }
}

function trace(replace, mode) {
  const log = [], error = {};
  let count = 0, title = "old", result, fault;
  const row = {
    get id() {
      log.push("read");
      if (mode === "read") throw error;
      return mode === "raw" ? "1" : 1;
    },
    get title() { assert.fail("old title must not be read"); },
    set title(text) {
      log.push("write");
      title = text;
      if (mode === "write") throw error;
    },
  };
  const array = [row, row];
  const replacement = [{ id: 2 }];
  replacement.splice = function (i, n) {
    log.push("splice");
    assert.equal(this, replacement);
    Array.prototype.splice.call(this, i, n);
    return { get 0() { throw error; } };
  };
  const model = { next_id: 2, filter: 1, get tasks() {
    log.push(++count);
    if (count === 1) return [];
    if (count === 3 && mode === "capture") throw error;
    if (count === 3 && mode === "short") return [];
    if (count === 4 && mode === "remove") return replacement;
    return new Proxy(array, { get(a, k) { log.push(k); return a[k]; } });
  } };
  try { result = replace(model, 1, mode === "remove" ? " " : " x "); }
  catch (e) { fault = e; }
  if (["read", "capture", "write", "remove"].includes(mode)) assert.equal(fault, error);
  else if (mode === "short") assert.equal(fault?.message, "Rust panic");
  else assert.equal(fault, undefined);
  if (mode === "write" || mode === "alias") assert.equal(title, "x");
  if (mode === "remove") assert.equal(replacement.length, 0);
  return { result, title, log, remaining: replacement.length };
}
for (const mode of ["read", "write", "alias", "raw", "short", "capture", "remove"])
  for (const replace of edit.slice(1)) assert.deepEqual(trace(replace, mode), trace(edit[0], mode));
for (const replace of edit) {
  const trap = { valueOf() { assert.fail("coercion"); }, toString() { assert.fail("coercion"); } };
  const invalid = { name: "TypeError", message: "Invalid Rust value" };
  const row = { id: 1, title: "old", done: false };
  const m = { tasks: [row], filter: 0, next_id: 2 };
  for (const text of [null, "\udc00", "\ud800", 1, new String("x"), trap])
    assert.throws(() => replace(m, 1, text), invalid);
  for (const bad of [null, Object.create(m), { ...m, tasks: Array(1) }, { ...m, filter: 3 },
    { ...m, tasks: [{ ...row, title: "\ud800" }] }])
    assert.throws(() => replace(bad, trap, trap), invalid);
  for (const id of [-1, 0.1, 2 ** 32, NaN, 1n, "1", trap])
    assert.throws(() => replace(m, id, trap), { name: "RangeError", message: "Expected a Rust u32" });
  assert.equal(row.title, "old");
}

for (const flags of [[], external.slice(0, -1)])
  emit("unprivileged" + flags.length, ["edit"], { flags, refusal: "unsupported storage-plan builtin" });
const flow = "editing requires its original closed call, branch and store schedule";
for (const [label, mutate, refusal] of [
  ["equality", loop => { loop[34].Assign[1].BinaryOp[0] = "Ne"; }, flow],
  ["cursor", (_, yes, no) => { no[3].Assign[1].BinaryOp[0].Add = "Wrap"; }, flow],
  ["alias", loop => { loop[27].Assign[1].Ref.kind = "Shared"; }, "projected mutable call requires its original closed reservation and String preparation"],
  ["destination", (_, yes) => { yes[8].Assign[0].kind.Projection[1].Field[1] = 0; }, flow],
  ["private", (_, yes, no, fn) => { fn.item_meta.attr_info.public = false; },
    "conditional vector update requires a public mutable record root"],
]) {
  const doc = JSON.parse(source);
  const fn = doc.translated.fun_decls.find(f => f?.item_meta.name.at(-1)?.Ident?.[0] === "edit");
  const kinds = b => b.statements.map(s => s.kind);
  const loop = kinds(kinds(kinds(fn.body.Structured.body)[12].Switch.branches[1])[5].Loop);
  mutate(loop, ...loop[35].Switch.branches.map(kinds), fn);
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
const dispatchFlow = "text dispatch requires exact selector, argument, write and cleanup order";
for (const [label, mutate, refusal] of [
  ["code", x => { x[3].Assign[1].Use[0].Copy[0].kind.Local = 3; }, dispatchFlow],
  ["duplicate", x => { x[10].Switch.data.branches[0][1] = 1; }, dispatchFlow],
  ["inner-tag", (x, arms) => { arms[3][2].Assign[1].Use[0].Copy[0].kind.Local = 2; }, dispatchFlow],
  ["callee", (x, arms) => { arms[1][4].Call.call.func = arms[0][4].Call.call.func; }, flow],
  ["bad-conversion", x => { x[4].Call.call.func.Regular.kind.Fun =
    x[10].Switch.branches[3].statements[3].kind.Call.call.func.Regular.kind.Fun; },
    "dispatch prefix requires the exact pure u32 TryFrom conversion"],
]) {
  const doc = JSON.parse(source);
  const d = doc.translated.fun_decls.find(f => f?.item_meta.name.at(-1)?.Ident?.[0] === "dispatch");
  const kinds = b => b.statements.map(s => s.kind);
  const steps = kinds(d.body.Structured.body);
  mutate(steps, steps[10].Switch.branches.map(kinds));
  emit(label, roots, { llbc: json(label + ".llbc", doc), refusal });
}
console.log({ histories, refusals, source: sha(source), js: sha(readFileSync(candidate.js)),
  declarations: sha(readFileSync(candidate.types)), dir });
