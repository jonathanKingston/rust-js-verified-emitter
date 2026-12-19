import { buildSync } from "esbuild";
import { copyFileSync, readFileSync, writeFileSync } from "node:fs";

function bundle(name, contents, wasm = false, external = []) {
  buildSync({
    stdin: { contents, resolveDir: process.cwd() },
    outfile: "assets/" + name + ".mjs",
    format: "esm",
    bundle: true,
    minify: true,
    target: "es2022",
    define: { WASM: String(wasm) },
    external,
    legalComments: "none",
  });
}

writeFileSync("index.html", readFileSync("page.html", "utf8").trim().replace(/\n */g, "") + "\n");
copyFileSync("work/program.bin", "assets/csv.bin");
bundle("worker", 'import "./worker.mjs"');
bundle("papa", 'export {run} from "./reference.mjs"');
bundle("fields", 'export {inspect} from "./fields.mjs"');
const runtime = "./work/pin/experiments/shared-bytecode/runtime/runtime.mjs";
for (const name of ["emitted", "direct", "jsvm", "wasmvm"]) {
  const wasm = name === "wasmvm";
  const external = ["./fields.mjs"];
  let loader = 'import {scan} from "./' + (name === "direct" ? "direct" : "work/emitted") + '.mjs";';
  if (name.endsWith("vm")) {
    const engine = "./" + name + "-runtime.mjs";
    const module = wasm
      ? 'await WebAssembly.compileStreaming(fetch(new URL("vm.wasm",import.meta.url)))'
      : "";
    bundle(
      name + "-runtime",
      `
      import {createRuntime} from "${runtime}";
      export const vm=createRuntime(${module});`,
      wasm,
    );
    external.push(engine);
    loader = `import {vm} from "${engine}";
      const response=await fetch(new URL("csv.bin",import.meta.url));
      if (!response.ok) throw Error("Program load failed");
      const {scan}=vm.load(new Uint8Array(await response.arrayBuffer())).exports;`;
  }
  bundle(
    name,
    loader +
      `
    import {inspect} from "./fields.mjs";
    export {scan};
    export function run(bytes, size) { return inspect(scan, bytes, size); }`,
    wasm,
    external,
  );
}
bundle("app", 'import "./app.mjs"');
buildSync({ entryPoints: ["style.css"], outfile: "assets/style.css", minify: true });
