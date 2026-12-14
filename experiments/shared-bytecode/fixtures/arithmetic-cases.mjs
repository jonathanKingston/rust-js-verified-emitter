export const amounts = ["decimal", "cents", "clock", "intervals", "ledger", "offset"];
export const names = [...amounts, "luhn", "residue", "isbn", "bucket", "date"];
const max = 0xffffffff;
export const examples = {
  decimal: ["4294967295!", 0],
  cents: ["42949672.95"],
  clock: ["23:59:59", 0],
  intervals: ["1-9,11-12,20-29"],
  ledger: ["+90,-110,+3", 20],
  offset: ["-13:59", 0],
  luhn: ["79927398713", 11],
  residue: ["0012 5689 3478", 31, 97],
  isbn: ["0-8044-2957-X"],
  bucket: [[42], 1, 1, 5, 7],
  date: ["2000-02-29", 0],
};
export function cases() {
  const rows = [];
  function add(k, b, ...args) {
    rows.push([k, Array.from(Buffer.from(b)), args]);
  }
  let seed = 0xa2594c18;
  const rand = (n) => {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return (seed >>> 0) % n;
  };
  for (const [k, [example, ...args]] of Object.entries(examples)) {
    const b = Buffer.from(example);
    for (let i = 0; i <= b.length; i++) add(k, b.subarray(0, i), ...args);
    for (let i = 0; i < b.length; i++) {
      for (const c of [0, 32, 43, 44, 45, 46, 47, 48, 49, 50, 53, 57, 58, 88, 255]) {
        const a = [...b];
        a[i] = c;
        add(k, a, ...args);
      }
    }
    for (let i = 0; i < 128; i++) {
      const a = Array.from({ length: rand(25) }, () => rand(256));
      add(k, a, ...args.map(() => [0, 1, max, max - 1, rand(a.length + 1), rand(2 ** 32)][rand(6)]));
    }
  }
  for (const s of ["0", "0.99", "42949672.96", "4294967296", "9999999999", "00000001234.56"]) {
    add("cents", s);
    add("decimal", " " + s, 1);
  }
  for (const s of ["0-4294967295", "1-4294967295,1-1", "7-6", "1-2,"]) add("intervals", s);
  for (const s of ["-1", "+1", "+0,-0", "-4294967295,+4294967295", "+1,-2,"]) {
    add("ledger", s, 0);
    add("ledger", s, max);
  }
  for (const year of ["0000", "0004", "1900", "2000", "2024", "2100", "9999"]) {
    for (let m = 0; m <= 13; m++)
      for (const d of ["00", "01", "28", "29", "30", "31", "32"])
        add("date", " " + year + "-" + String(m).padStart(2, "0") + "-" + d, 1);
  }
  for (let i = 0; i < 256; i++) {
    add("decimal", [i], 0);
    add("residue", [i], max, 97);
    add("luhn", [i, 48], 2);
    add("isbn", [...Buffer.from("080442957"), i]);
  }
  for (const a of [0, 1, 2, max])
    for (const c of [0, 1, 2, max])
      for (const seed of [0, 1, max - 1, max])
        for (const width of [0, 1, 7, max]) add("bucket", [1, 255], a, c, seed, width);
  for (let i = 0; i < 512; i++) {
    const seed = rand(2 ** 32),
      width = rand(2 ** 32);
    add("bucket", [rand(256)], 1, 1, seed, width);
    add("residue", i % 2 ? "" : "8", seed, width);
  }
  add("residue", "0000", max - 1, max);
  add("residue", "", max, 0);
  add("luhn", "9".repeat(4096), 4096);
  add("residue", "1234".repeat(1024), 0, 97);
  add("intervals", "1-3,".repeat(256) + "9-12");
  add("ledger", "+1,-1,".repeat(256) + "+1", 0);
  return rows;
}
