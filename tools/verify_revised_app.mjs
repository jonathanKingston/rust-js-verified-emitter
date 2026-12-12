// Two-root LLBC CLI or private proof-driver outputs for the revised app.
// No edits to either backend's JavaScript or declarations are permitted.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { requireProcessSuccess } from "./lean_rejection.mjs";

const args = process.argv.slice(2);
const functional = args[0] === "--checked-functional";
if (functional) args.shift();
assert.equal(args.length, functional ? 6 : 7);
const frontend = functional ? "aeneas" : "llbc";
const [producer, source, bindings, staged, output, modules, renderer] = args.map(x => resolve(x));
const repo = fileURLToPath(new URL("../", import.meta.url));
const file = name => join(output, name);
const read = name => readFileSync(file(name));
const write = (name, body) => writeFileSync(file(name), body, { flag: "wx" });
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
function copy(input, name) {
  mkdirSync(dirname(file(name)), { recursive: true });
  copyFileSync(input, file(name));
}
function run(label, program, args) {
  const result = spawnSync(program, args, { encoding: "utf8", timeout: 120_000 });
  if (result.status !== 0) console.error(result.stdout, result.stderr);
  requireProcessSuccess(result, label);
}

mkdirSync(output, { recursive: true });
assert.deepEqual(readdirSync(output), []);
const roots = ["mount", "unmount"];
write("roots.json", JSON.stringify({ roots, exports: roots.map((name, i) => ({ name, function: i })),
  boundary: "checked_rust_scalars" }));
for (const dir of ["dist", "repeat"]) {
  mkdirSync(file(dir));
  if (functional) {
    const runDir = dir === "dist" ? "first-app" : "repeat-app";
    for (const name of ["todo-dom.mjs", "todo-dom.d.mts"]) copy(join(producer, runDir, name), dir + "/" + name);
  } else {
    run("revised shared LLBC " + dir, producer, ["llbc", source, file("roots.json"),
      file(dir + "/todo-dom.mjs"), "--host-bindings", bindings, "--wire-views", "--external-views"]);
  }
}
for (const ext of ["mjs", "d.mts"]) {
  const name = "todo-dom." + ext;
  assert.deepEqual(read("dist/" + name), read("repeat/" + name));
  copy(join(staged, name), "abi/production." + ext);
  copy(file("dist/" + name), "abi/shared." + ext);
}
for (const name of ["dom-checked.mjs", "dom-idl.mjs", "scalar.mjs", "todo-entry.mjs"]) {
  copy(join(staged, name), "dist/" + name);
}
copy(join(staged, "scalar.mjs"), "abi/scalar.mjs");
if (functional) {
  for (const name of ["roles.json", "schedule.json"]) copy(join(producer, name), "checked/" + name);
} else {
  copy(renderer, "isolated/render.mjs");
  for (const name of ["dom-checked.mjs", "dom-idl.mjs", "scalar.mjs", "todo-dom.mjs"]) {
    copy(join(staged, name), "isolated/" + name);
  }
}
for (const name of ["dom-checked.mjs", "checks.mjs", "test.html", "consumer.mts"]) {
  copy(join(repo, "tools/revised-app", name), "abi/" + name);
}
for (const name of ["browser/todo/test.html", "browser/todo/index.html", "browser/todo/app.css",
  "tools/dom_listener_lifetime_checks.mjs"]) copy(join(repo, name), name);
for (const name of ["todomvc-common/base.css", "todomvc-app-css/index.css"]) {
  copy(join(modules, name), "node_modules/" + name);
}
run("revised shared public API", process.execPath, [join(modules, "typescript/bin/tsc"), "--strict",
  "--noEmit", "--target", "es2024", "--module", "nodenext", file("abi/consumer.mts")]);
run("revised shared bundle", join(modules, ".bin/esbuild"), [file("dist/todo-entry.mjs"),
  "--bundle", "--format=esm", "--target=es2024", "--log-level=error", "--outfile=" + file("dist/todo-app.mjs")]);
const files = Object.fromEntries(readdirSync(output, { recursive: true, withFileTypes: true })
  .filter(f => f.isFile()).map(f => {
    const name = join(f.parentPath, f.name).slice(output.length + 1);
    return [name, sha(read(name))];
  }));
write("build.json", JSON.stringify({ complete: true, frontend, files,
  source: sha(readFileSync(source)), bindings: sha(readFileSync(bindings)) }, null, 2));
console.log("Revised two-root", frontend, "passed repeat bytes and strict TS", output, files["dist/todo-dom.mjs"]);
