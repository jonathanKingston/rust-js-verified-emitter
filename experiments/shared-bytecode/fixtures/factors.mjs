import { bytes } from "./bytes.mjs";
function check(b, n) {
  bytes(b);
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw RangeError("Expected a Rust u32");
}
function panic() {
  throw Error("Rust panic");
}

export function hex_chunk(b, n) {
  check(b, n);
  for (let i = 0; i < b.length; i++) {
    const c = b[i],
      lower = c | 32;
    const digit = c >= 48 && c <= 57 ? c - 48 : lower >= 97 && lower <= 102 ? lower - 87 : panic();
    n = n * 16 + digit;
    if (n > 0xffffffff) panic();
  }
  return n;
}
export function be_word(b, i) {
  check(b, i);
  if (i + 4 > b.length) panic();
  return ((b[i] << 24) | (b[i + 1] << 16) | (b[i + 2] << 8) | b[i + 3]) >>> 0;
}
export function vlq(b, i) {
  check(b, i);
  if (b[i] === 128) panic();
  let value = 0;
  while (i < b.length) {
    const c = b[i++];
    value = value * 128 + (c & 127);
    if (value > 0xffffffff) panic();
    if (c < 128) return { value, end: i };
  }
  panic();
}
export function codepoint(b, i) {
  check(b, i);
  const c = b[i++];
  if (c < 128) return { value: c, end: i };
  if (c === undefined || c < 194 || c > 244) panic();
  const n = c < 224 ? 1 : c < 240 ? 2 : 3;
  let value = c & (63 >> n);
  for (let k = 0; k < n; k++) {
    const d = b[i++];
    if ((d & 192) !== 128) panic();
    value = (value << 6) | (d & 63);
  }
  if (
    (n === 2 && value < 2048) ||
    (n === 3 && value < 65536) ||
    (value >= 0xd800 && value <= 0xdfff) ||
    value > 0x10ffff
  )
    panic();
  return { value, end: i };
}
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
export function unicode_sum(b, sum) {
  check(b, sum);
  let count = 0,
    text;
  try {
    text = decoder.decode(b);
  } catch {
    panic();
  }
  for (const c of text) {
    if ((sum += c.codePointAt(0)) > 0xffffffff) panic();
    count++;
  }
  return { count, sum };
}
