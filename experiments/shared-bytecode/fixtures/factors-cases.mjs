export const names = ["hex_chunk", "be_word", "vlq", "codepoint", "unicode_sum"];
export const fields = { vlq: ["value", "end"], codepoint: ["value", "end"], unicode_sum: ["count", "sum"] };
const max = 0xffffffff;
export const tasks = [
  ["hex_chunk", "Ff990aE5", 0],
  ["be_word", [1, 128, 50, 255, 6], 1],
  ["vlq", [143, 255, 255, 255, 127], 0],
  ["codepoint", "🦀", 0],
  ["unicode_sum", "A©€🦀".repeat(256), 0],
];
export function cases() {
  const rows = [];
  const add = (k, b, n) => rows.push([k, [...Buffer.from(b)], [n]]);
  for (const [k, b, n] of tasks) add(k, b, n);
  for (let c = 0; c < 256; c++) {
    add("hex_chunk", [c], 0);
    for (const seed of [0x0fffffff, 0x10000000, max]) add("hex_chunk", [c], seed);
    for (const d of [0, 65, 127, 128, 143, 144, 159, 160, 191, 192, 255]) {
      add("codepoint", [33, c, d, 128, 128], 1);
      add("vlq", [c, d, 127], 0);
    }
    add("be_word", [0, c, 128, 255, 31], 1);
  }
  for (const b of [
    [],
    [128],
    [255, 255, 255, 255, 255],
    [143, 255, 255, 255, 127],
    [144, 128, 128, 128, 0],
    [129, 128, 128, 128, 128, 0],
    [244, 143, 191, 191],
    [237, 160, 128],
    [224, 159, 191],
    [244, 144, 128, 128],
    [240, 128, 128, 128],
    [255, 97, 255],
    Buffer.from("\ufeff🍋α"),
    Buffer.from("FFFFFFFF0"),
  ]) {
    for (let i = 0; i <= b.length; i++)
      for (const k of names) for (const n of [0, 1, max]) add(k, b.slice(0, i), n);
  }
  let seed = 0x73044e7d;
  function rand(n) {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return (seed >>> 0) % n;
  }
  for (let i = 0; i < 512; i++) {
    const b = Array.from({ length: rand(14) }, () => rand(256));
    for (const k of names) add(k, b, rand(5));
    const s = String.fromCodePoint(rand(0x110000));
    add("unicode_sum", s + "a", i % 2 ? 0 : max - rand(0x110000));
    add("codepoint", s, 0);
  }
  // First failure when an earlier arithmetic trap competes with
  // malformed trailing data or an out-of-bounds read.
  add("unicode_sum", [65, 255], max);
  add("hex_chunk", "A!", max);
  add("vlq", [144, 128, 128, 128, 128], 0);
  return rows;
}
