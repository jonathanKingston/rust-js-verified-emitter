// Compile once. Split and self-contained modules use the same interpreter
// source, checked JS roots and bytecode. Only transport and loading differ.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync as read, writeFileSync as write } from "node:fs";
import { buildSync } from "esbuild";
import { out, groups, keys, fast, engines } from "./common.mjs";

execFileSync(process.argv[3], [out("library.llbc"), out("library"), ...keys], { stdio: "inherit" });
function bundle(name, contents, wasm = false, external = []) {
  const result = buildSync({
    stdin: { contents, resolveDir: import.meta.dirname },
    format: "esm",
    bundle: true,
    minify: true,
    write: false,
    target: "es2022",
    legalComments: "none",
    define: { WASM: String(wasm) },
    external,
  });
  const bytes = Buffer.from(result.outputFiles[0].contents);
  assert.doesNotMatch(bytes.toString(), /\b(?:eval|Function)\s*\(/);
  write(out(name + ".mjs"), bytes);
  return bytes.toString();
}
mkdirSync(out("app"));
const generated = JSON.stringify(out("library.mjs"));
bundle(
  "hand",
  Object.entries(groups)
    .map(([name, g]) => "export {" + g.names.join(",") + '} from "./fixtures/' + name + '.mjs";')
    .join("\n"),
);
bundle("direct", "export {" + keys.join(",") + "} from " + generated);
const wasmBytes = read(out("w.wasm")),
  program = read(out("library.bin"));
const vm = new WebAssembly.Module(wasmBytes);
assert.deepEqual(WebAssembly.Module.imports(vm), []);
assert.deepEqual(
  WebAssembly.Module.exports(vm).map((e) => [e.name, e.kind]),
  [
    ["a", "memory"],
    ["b", "function"],
    ["c", "global"],
    ["d", "global"],
  ],
);
const literal = (b) => 'Uint8Array.fromBase64("' + b.toString("base64") + '")';
const prelude = 'import {createRuntime} from "./runtime/runtime.mjs";';
for (const engine of engines) {
  const wasm = engine === "wasm";
  const shared = "../" + engine + ".mjs";
  const module = wasm
    ? 'await WebAssembly.compileStreaming(fetch(new URL("./w.wasm",import.meta.url)))'
    : "undefined";
  bundle(
    engine,
    prelude +
      "const vm=createRuntime(" +
      module +
      ");" +
      'export async function load(url){const res=await fetch(new URL("0.bin",url));' +
      'if(!res.ok)throw Error("Program load failed");return vm.load(await res.bytes()).exports}',
    wasm,
  );
  for (const plan of ["base", "both"]) {
    const mode = engine + "-" + plan;
    const api =
      plan === "both"
        ? "import {" +
          fast.join(",") +
          "} from " +
          generated +
          ";export const fallback=api;export default {...api," +
          fast.join(",") +
          "};"
        : "export default api;";
    bundle(
      "app/" + mode,
      'import {load} from "' + shared + '";const api=await load(import.meta.url);' + api,
      wasm,
      [shared],
    );
    const inline = wasm ? "await WebAssembly.compile(" + literal(wasmBytes) + ")" : "undefined";
    const text = bundle(
      "one-" + mode,
      prelude + "const api=createRuntime(" + inline + ").load(" + literal(program) + ").exports;" + api,
      wasm,
    );
    assert.doesNotMatch(text, /\b(?:fetch|import)\s*\(/);
    const embedded = [...text.matchAll(/fromBase64\("([^"]+)"\)/g)].map((m) => Buffer.from(m[1], "base64"));
    assert.deepEqual(embedded, wasm ? [wasmBytes, program] : [program]);
  }
}
