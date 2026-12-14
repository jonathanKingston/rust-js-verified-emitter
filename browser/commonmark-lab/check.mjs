import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync as read } from "node:fs";
import { createHash } from "node:crypto";
import { gzipSync, brotliCompressSync, constants } from "node:zlib";
export const site = "../../dist/commonmark-lab/";
const data = (path) => JSON.parse(read(site + path));
export const cases = data("cases.json"),
  limits = data("limits.json"),
  spec = data("spec.json"),
  routes = data("routes.json");
const hash = (bytes) => createHash("sha256").update(bytes).digest("hex");
assert.equal(spec.length, 652);
assert.deepEqual(
  spec.map((x) => x.example),
  Array.from({ length: 652 }, (_, i) => i + 1),
);
assert.equal(
  hash(read(site + "spec.json")),
  "d431b29d97b6f73e69d547109cf5081578fac931e72afe95639ebe766c1b2a20",
);

// Independent native executable. Send and receive length-prefixed UTF-8.
export function parity() {
  const extra = [
    "",
    "\0\r\né",
    "> a\r- b",
    "😀".repeat(4096),
    "#".repeat(16384),
    "<script>throw 1</script>\n\n![x](https://example.invalid/x)",
    ...Array.from({ length: 128 }, (_, i) =>
      Array.from({ length: i }, (_, j) =>
        " xy\n\t&\\_[>!#(<*]é\0\x60".at((31 * i + j * j + 17 * j) % 19),
      ).join(""),
    ),
  ];
  const inputs = [...cases, ...spec, ...limits].map((x) => x.markdown).concat(extra);
  const tape = inputs.flatMap((text) => {
    const bytes = Buffer.from(text);
    const header = Buffer.alloc(4);
    header.writeUInt32LE(bytes.length);
    return [header, bytes];
  });
  const native = execFileSync("../../target/commonmark/native", [site + "entities.bin"], {
    input: Buffer.concat(tape),
    maxBuffer: 64 << 20,
  });
  let p = 0;
  const expected = inputs.map(() => {
    const length = native.readUInt32LE(p);
    p += 4;
    const html = native.subarray(p, p + length);
    p += length;
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(html);
  });
  assert.equal(p, native.length);
  assert.deepEqual(
    expected.slice(0, cases.length),
    cases.map((x) => x.html),
  );
  return {
    inputs,
    expected,
    summary: {
      documents: inputs.length,
      bytesWithLengths: p,
      inputsSHA256: hash(JSON.stringify(inputs)),
      htmlSHA256: hash(JSON.stringify(expected)),
    },
  };
}

export const runtimeFile = (path) => path.endsWith("-runtime.mjs") || path === "vm.wasm";

export function delivery() {
  const files = {},
    bytes = {};
  for (const [name, paths] of Object.entries(routes)) {
    for (const path of paths) {
      if (files[path]) continue;
      const raw = read(site + path);
      files[path] = {
        raw: raw.length,
        gzip9: gzipSync(raw, { level: 9 }).length,
        br11: brotliCompressSync(raw, { params: { [constants.BROTLI_PARAM_QUALITY]: 11 } }).length,
        sha256: hash(raw),
      };
    }
    const sum = (list) =>
      Object.fromEntries(
        ["raw", "gzip9", "br11"].map((k) => [k, list.reduce((n, path) => n + files[path][k], 0)]),
      );
    // New package, only the generic VM files cached. Keep charging renderer,
    // dictionary, entry, worker and program. Check the cache with a second worker.
    const marginal = paths.filter((p) => !runtimeFile(p));
    bytes[name] = { paths, cold: sum(paths), vmCached: sum(marginal) };
  }
  return {
    files,
    bytes,
    casesSHA256: hash(read(site + "cases.json")),
    limitsSHA256: hash(read(site + "limits.json")),
    specSHA256: hash(read(site + "spec.json")),
  };
}
