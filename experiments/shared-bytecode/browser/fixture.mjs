import assert from "node:assert/strict";
import { native } from "../common.mjs";

// Three screens in one expense review. Use different documents at each
// navigation. No benchmark buffers from the selection run.
export const screens = ["review/list", "review/detail", "export/archive"];
function document(i) {
  const notes = Array.from(
    { length: [5, 12, 9][i] },
    (_, n) => "Línea " + (n + 1) + " · Dépôt → Malmö, café + 地下鉄 🚇",
  ).join("\n");
  const thumbnail = Array.from({ length: [64, 184, 128][i] }, (_, n) => [
    1 + ((n * 7 + i) % 23),
    ((n >> 1) * 41 + i * 3) % 256,
  ]).flat();
  const entries = Array.from(
    { length: [12, 24, 18][i] },
    (_, n) => (n % 3 ? "-" : "+") + (n * 11 + i + 3),
  ).join(",");
  return [
    notes,
    thumbnail,
    entries,
    ["15.90", "42.35", "128.00"][i],
    ["09:17:03", "12:36:15", "18:49:21"][i],
    "1-2,4-7,9-11",
    "R" + (10341 + i) + "-EU",
  ];
}
export const data = screens.map((_, i) => document(i));
export function expected() {
  const rows = data.map(([note, image, entries, total, stamp, pages, serial]) => [
    ["unicode_sum", note, 0],
    ["run_stats", image, 0],
    ["ledger", entries, 5000],
    ["cents", total, 0],
    ["clock", stamp, 0],
    ["intervals", pages, 0],
    ["decimal", serial, 1],
    ["run_pair", image, 0],
  ]);
  const checks = [
    ["unicode_sum", [65, 255], 4294967295],
    ["run_stats", [8], 0],
    ["ledger", "-3", 1],
    ["unicode_sum", [237, 160, 128], 0],
  ];
  const all = [...rows.flat(), ...checks];
  const answers = native(all.map(([k, b, n]) => [k, Array.from(Buffer.from(b)), [n]]));
  assert.deepEqual(answers.splice(24), Array(4).fill("panic"));
  return rows.map((_, i) => answers.slice(i * 8, i * 8 + 8));
}
const fields = [
  ["count", "sum"],
  ["pixels", "dark", "changes"],
  ["closing", "lowest", "postings"],
  null,
  ["hours", "minutes", "seconds"],
  null,
  ["value", "end"],
  ["pixels", "end", "same"],
];
export function verify(r, native, names, hybrid, last) {
  assert(!r.error, r.error);
  assert.deepEqual(r.keys, names);
  assert.equal(r.first.length, fields.length);
  for (const [i, keys] of fields.entries()) {
    const v = r.first[i];
    if (keys) assert.deepEqual(Object.keys(v).sort(), [...keys].sort());
    assert.equal(keys ? keys.map((k) => +v[k]).join(" ") : String(v), native[i]);
  }
  assert.equal(typeof r.first[7].same, "boolean");
  assert.equal(Boolean(r.fallback), hybrid);
  if (hybrid) assert.deepEqual(r.changed, ["run_stats", "unicode_sum"]);
  for (const path of hybrid ? [r.api, r.fallback] : [r.api]) {
    assert.deepEqual(path.recovered, r.first);
    assert.deepEqual(path.traps, Array(4).fill("Error: Rust panic"));
  }
  if (last) {
    const [note, image, ledger, cents, clock, pages, serial, pair] = r.first;
    const hot = note.sum ^ image.pixels;
    const other = ledger.closing ^ cents ^ clock.minutes ^ pages ^ serial.value ^ pair.pixels;
    for (const times of hybrid ? [r.times, r.slow] : [r.times]) {
      for (const [name, value] of Object.entries({ hot, other, mixed: hot ^ other })) {
        assert.equal(times[name].checksum, (value * 400) >>> 0);
        assert(times[name].us > 0);
      }
    }
  }
}
