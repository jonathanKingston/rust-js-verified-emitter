export const fields = {
  run: ["count", "level", "end", "dark"],
  run_pair: ["pixels", "end", "same"],
  run_stats: ["pixels", "dark", "changes"],
};
export const names = ["run", "run_stats", "run_pair", "run_triple", "run_after"];
const max = 0xffffffff;
const packet = [1, 255, 7, 0, 11, 0, 4, 128, 31, 127];
export const tasks = [
  ["run", packet, 2],
  ["run_pair", packet, 2],
  ["run_triple", packet, 0],
  ["run_after", packet, 0],
  ["run_stats", Array.from({ length: 256 }, () => packet).flat(), 7],
];
function random(seed) {
  return (n) => {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return (seed >>> 0) % n;
  };
}
export function cases() {
  const rows = [];
  const add = (b, n) => {
    for (const k of names) rows.push([k, b, [n]]);
  };
  for (let n = 0; n <= packet.length; n++)
    for (const at of [0, 1, 2, 6, n, n + 1, max - 1, max]) add(packet.slice(0, n), at);
  for (let i = 0; i < 256; i++) {
    add([i, 128, 10, i, 99, 127], 0);
    add([1, i, 1, i, 1, 255 - i], 0);
    add([1, i, 0], max);
  }
  const rand = random(0x185e521c);
  for (let i = 0; i < 1024; i++) {
    const bytes = Array.from({ length: rand(60) }, () => rand(256));
    if (bytes.length && i % 4 === 0) bytes[rand(bytes.length)] = 0;
    add(bytes, [0, 0, 1, rand(16), max - rand(4096)][i % 5]);
  }
  for (const [k, b, n] of tasks) rows.push([k, b, [n]]);
  // First-failure order, including a call whose entire result is discarded.
  add([0], 0);
  add([1, 41, 0], max);
  add([255, 41, 1], max - 254);
  add([2, 41, 99, 42, 0], 0);
  return rows;
}
