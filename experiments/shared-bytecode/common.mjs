import { realpathSync } from "node:fs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { resolve } from "node:path";
import * as numbers from "./fixtures/arithmetic-cases.mjs";
import * as factors from "./fixtures/factors-cases.mjs";
import * as runs from "./fixtures/returns-cases.mjs";

assert(process.execArgv.includes("--disallow-code-generation-from-strings"));
const root = realpathSync(process.argv[2]);
export const out = (path) => resolve(root, path);
export const groups = { arithmetic: numbers, factors, returns: runs };
export const keys = Object.values(groups).flatMap((g) => g.names);
export const fast = ["run_stats", "unicode_sum"];
export const engines = ["js", "wasm"];
export function native(rows) {
  const input = rows
    .map(([k, bytes, args]) => [k, ...[...args, 0, 0, 0, 0].slice(0, 4), ...bytes].join(" ") + "\n")
    .join("");
  const lines = execFileSync(out("native"), [], { input, encoding: "utf8", maxBuffer: 8 << 20 })
    .trimEnd()
    .split("\n");
  assert.equal(lines.length, rows.length);
  return lines;
}
