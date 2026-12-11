import { createHash } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const browserFiles = [
  "browser/todo/test.html",
  "browser/todo/index.html",
  "browser/todo/app.css",
  "tools/dom_listener_lifetime_checks.mjs",
];
const packageFiles = [
  "node_modules/todomvc-common/base.css",
  "node_modules/todomvc-app-css/index.css",
];
const abiFiles = ["fixture.html", "subject.html", "fixture.mjs", "assertions.mjs"];
const runtimeFiles = {
  "dist/todo-dom-legacy.mjs": "dist/todo-dom-legacy.mjs",
  "dist/dom-checked.mjs": "dist/dom-checked.mjs",
  "dist/scalar.mjs": "dist/scalar.mjs",
  // index.html uses this route. Serve the generated entry itself so the
  // browser imports the exact compiler module without a bundler rewriting it.
  "dist/todo-app.mjs": "dist/todo-entry.mjs",
};
const generatedFiles = ["todo-dom.mjs", "todo-dom.d.mts"];
const hash = bytes => createHash("sha256").update(bytes).digest("hex");

export async function stageSharedTodo(app, staged, output, frontend = "llbc") {
  if (frontend !== "llbc" && frontend !== "aeneas") throw new Error("Unknown TodoMVC frontend");
  const generated = "todo-shared-" + frontend;
  const revision = (await readFile(join(staged, "source-revision"), "utf8")).trim();
  const pinned = (await readFile(join(app, "tools/fixtures/original-todo-revision"), "utf8")).trim();
  if (!/^[0-9a-f]{40}$/.test(revision) || revision !== pinned) {
    throw new Error("Shared TodoMVC source revision differs from its pin");
  }
  const inputs = {};
  for (const name of ["todo-dom.llbc", "dom-bindings.json", generated + "/roots.json"]) {
    const bytes = await readFile(join(staged, name));
    if (!bytes.length) throw new Error(`Missing content in ${name}`);
    inputs[name] = hash(bytes);
  }

  const assets = new Map();
  for (const name of browserFiles) {
    assets.set(name, await readFile(join(staged, "source", name)));
  }
  for (const name of packageFiles) {
    assets.set(name, await readFile(join(app, name)));
  }
  const frontendFiles = frontend === "aeneas" ? ["host-throw.html", "host-throw.mjs"] : [];
  for (const name of [...abiFiles, ...frontendFiles]) {
    assets.set("app-abi/" + name, await readFile(join(app, "tools/fixtures/todo-app-abi", name)));
  }
  for (const [name, source] of Object.entries(runtimeFiles)) {
    assets.set(name, await readFile(join(staged, source)));
  }
  for (const name of generatedFiles) {
    const first = await readFile(join(staged, generated, "first", name));
    const repeat = await readFile(join(staged, generated, "repeat", name));
    if (!first.length || !first.equals(repeat)) {
      throw new Error(`Shared TodoMVC ${name} is empty or differs between builds`);
    }
    assets.set(`dist/${name}`, first);
  }

  const files = {};
  for (const [name, bytes] of assets) {
    if (!bytes.length) throw new Error(`Missing content in ${name}`);
    const path = join(output, name);
    await mkdir(dirname(path), { recursive: true });
    await writeFile(path, bytes, { flag: "wx" });
    files[name] = hash(bytes);
  }
  await writeFile(
    join(output, "build.json"),
    JSON.stringify({ complete: true, revision, inputs, files, ...(frontend === "aeneas" ? {frontend} : {}) }, null, 2) + "\n",
    { flag: "wx" },
  );
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  const [app, staged, output, frontend] = process.argv.slice(2);
  if (!app || !staged || !output) throw new Error("Expected app, build staging directory and browser fixture directory");
  await stageSharedTodo(app, staged, output, frontend);
}
