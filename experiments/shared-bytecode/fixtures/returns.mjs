import { bytes } from "./bytes.mjs";
function check(b, n) {
  bytes(b);
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw RangeError("Expected a Rust u32");
}
function panic() {
  throw Error("Rust panic");
}
function valid(b, i) {
  if (!b[i] || i + 1 >= b.length) panic();
}
export function run(b, i) {
  check(b, i);
  valid(b, i);
  return { count: b[i], level: b[i + 1], end: i + 2, dark: b[i + 1] < 128 };
}
export function run_stats(b, pixels) {
  check(b, pixels);
  let dark = 0,
    changes = 0;
  for (let i = 0; i < b.length; i += 2) {
    valid(b, i);
    if ((pixels += b[i]) > 0xffffffff) panic();
    if (b[i + 1] < 128) dark += b[i];
    if (i && b[i + 1] !== b[i - 1]) changes++;
  }
  return { pixels, dark, changes };
}
export function run_pair(b, i) {
  check(b, i);
  valid(b, i);
  valid(b, i + 2);
  return { pixels: b[i] + b[i + 2], end: i + 4, same: b[i + 1] === b[i + 3] };
}
export function run_triple(b, i) {
  const pair = run_pair(b, i);
  valid(b, pair.end);
  return pair.pixels + b[pair.end];
}
export function run_after(b, i) {
  check(b, i);
  valid(b, i);
  valid(b, i + 2);
  return b[i + 3];
}
