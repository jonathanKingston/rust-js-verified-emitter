import { buildSync } from "esbuild";
import { writeFileSync } from "node:fs";

const [, , build, site] = process.argv;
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
    external: ["./js-runtime.mjs", "./wasm-runtime.mjs"],
    outfile: site + "/" + name + ".mjs",
  });
}

const io = 'import {bind} from "./engine/io.mjs";';
bundle(
  "emitted",
  io +
    "import {render} from " +
    JSON.stringify(build + "/engine.mjs") +
    ";" +
    "import {words} from " +
    JSON.stringify(build + "/memory.mjs") +
    ";" +
    "export default await bind(words,render);",
);
bundle("direct", 'export {default} from "./direct.mjs";');
for (const engine of ["js", "wasm"]) {
  bundle(
    engine + "-runtime",
    "export {load} from " + JSON.stringify(build + "/vm.mjs") + ";",
    engine === "wasm",
  );
  bundle(
    engine + "-vm",
    io +
      'import {load} from "./' +
      engine +
      '-runtime.mjs";' +
      'const {words,render}=await load(new URL("engine.bin",import.meta.url));' +
      "export default await bind(words,render);",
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
  emitted: ["entities.bin"],
  direct: ["entities.bin", "direct.wasm"],
  "js-vm": ["entities.bin", "engine.bin", "js-runtime.mjs"],
  "wasm-vm": ["entities.bin", "engine.bin", "wasm-runtime.mjs", "vm.wasm"],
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
