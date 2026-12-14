import { buildSync } from "esbuild";
import { writeFileSync } from "node:fs";

const [, , build, site, vm] = process.argv;
function bundle(name, contents, wasm = false) {
  buildSync({
    stdin: { contents, resolveDir: import.meta.dirname },
    bundle: true,
    charset: "utf8",
    minify: true,
    format: "esm",
    target: "es2024",
    legalComments: "none",
    define: { WASM: String(wasm) },
    external: ["./host.mjs", "./js-runtime.mjs", "./wasm-runtime.mjs"],
    outfile: site + "/" + name + ".mjs",
  });
}

const host = 'import {renderer} from "./host.mjs";';
bundle("host", 'export {renderer} from "./writer.mjs";');
bundle(
  "emitted",
  host + "import * as api from " + JSON.stringify(build + "/md.mjs") + ";export default renderer(api);",
);
bundle("direct", host + 'import {api} from "./direct.mjs"; export default renderer(api);');
for (const engine of ["js", "wasm"]) {
  const wasm = engine === "wasm";
  const mod = wasm ? 'await WebAssembly.compileStreaming(fetch(new URL("vm.wasm", import.meta.url)))' : "";
  bundle(
    engine + "-runtime",
    "import {createRuntime} from " +
      JSON.stringify(vm + "/runtime/runtime.mjs") +
      ";export const vm=createRuntime(" +
      mod +
      ");",
    wasm,
  );
  bundle(
    engine + "-vm",
    host +
      'import {vm} from "./' +
      engine +
      '-runtime.mjs";' +
      'const res=await fetch(new URL("md.bin",import.meta.url)); if(!res.ok) throw Error("Program unavailable");' +
      "export default renderer(vm.load(new Uint8Array(await res.arrayBuffer())).exports);",
  );
}

bundle(
  "commonmark",
  'import {Parser, HtmlRenderer} from "commonmark";' +
    "const reader=new Parser(), writer=new HtmlRenderer({safe:false});" +
    "export default text=>writer.render(reader.parse(text));",
);
bundle("cmark", 'export {default} from "./cmark.mjs";');

// Same entry modules for the page, parity tests and timings.
const files = {
  emitted: ["host.mjs"],
  direct: ["host.mjs", "direct.wasm"],
  "js-vm": ["host.mjs", "md.bin", "js-runtime.mjs"],
  "wasm-vm": ["host.mjs", "md.bin", "wasm-runtime.mjs", "vm.wasm"],
  commonmark: [],
  cmark: ["cmark.wasm"],
};
for (const name in files) files[name].unshift("worker.mjs", name + ".mjs");
writeFileSync(site + "/routes.json", JSON.stringify(files));
// Preserve dynamic import URLs. The worker is a separate HTTP response.
buildSync({
  entryPoints: ["worker.mjs"],
  format: "esm",
  minify: true,
  target: "es2024",
  outfile: site + "/worker.mjs",
});
