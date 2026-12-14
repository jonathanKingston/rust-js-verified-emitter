import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync as read } from "node:fs";
import { createHash } from "node:crypto";
import { gzipSync, brotliCompressSync, constants } from "node:zlib";
import * as kernel from "../../target/commonmark/md.mjs";
import { renderer } from "./writer.mjs";

export const site = "../../dist/commonmark-lab/";
const data = (path) => JSON.parse(read(site + path));
export const cases = data("cases.json"),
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

// Repeat every operation in native Rust, then replay the writer driven only
// by the native answers. Verify its entire call sequence, including inputs.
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
  const inputs = [...cases, ...spec].map((x) => x.markdown).concat(extra);
  const tape = [],
    operations = [];
  const record = (tag, op) => (bytes, index) => {
    const args = Buffer.alloc(9);
    args[0] = tag;
    args.writeUInt32LE(index, 1);
    args.writeUInt32LE(bytes.length, 5);
    tape.push(args, bytes);
    const result = op(bytes, index);
    operations.push(result);
    return result;
  };
  const outputs = inputs.map(renderer({ block: record(0, kernel.block), inline: record(1, kernel.inline) }));
  const native = execFileSync("../../target/commonmark/native", [], {
    input: Buffer.concat(tape),
    maxBuffer: 64 << 20,
  });
  let p = 0,
    n = 0;
  const replay = (tag) => (bytes, index) => {
    const args = tape[n++];
    assert.equal(args[0], tag);
    assert.equal(args.readUInt32LE(1), index);
    assert.deepEqual(bytes, tape[n++]);
    const word = () => native.readUInt32LE((p += 4) - 4);
    const answer = { kind: word(), start: word(), end: word(), next: word(), arg: word() };
    assert.deepEqual(answer, operations[n / 2 - 1]);
    return answer;
  };
  const expected = inputs.map(renderer({ block: replay(0), inline: replay(1) }));
  assert.deepEqual(outputs, expected);
  assert.equal(n, tape.length);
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
      operations: p / 20,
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
    // writer, entry, worker and program. Check the cache with a second worker.
    const marginal = paths.filter((p) => !runtimeFile(p));
    bytes[name] = { paths, cold: sum(paths), vmCached: sum(marginal) };
  }
  return {
    files,
    bytes,
    casesSHA256: hash(read(site + "cases.json")),
    specSHA256: hash(read(site + "spec.json")),
  };
}
