import { bytes } from "./bytes.mjs";
function word(n) {
  if (!Number.isInteger(n) || n < 0 || n > 4294967295) throw RangeError("Expected a Rust u32");
}
function panic() {
  throw Error("Rust panic");
}
function checked(n) {
  if (n < 0 || n > 4294967295) panic();
  return n;
}
function digit(c) {
  if (!(c >= 48 && c <= 57)) panic();
  return c - 48;
}
function number(b, i) {
  let value = digit(b[i++]);
  while (b[i] >= 48 && b[i] <= 57) value = checked(value * 10 + (b[i++] - 48));
  return { value, end: i };
}
export function decimal(b, i) {
  bytes(b);
  word(i);
  return number(b, i);
}
function pair(b, i) {
  return 10 * digit(b[i]) + digit(b[i + 1]);
}
export function cents(b) {
  bytes(b);
  const { value, end } = number(b, 0);
  if (b[end] !== 46 || b.length !== end + 3) panic();
  return checked(value * 100 + pair(b, end + 1));
}
export function clock(b, i) {
  bytes(b);
  word(i);
  const hours = pair(b, i),
    minutes = pair(b, i + 3),
    seconds = pair(b, i + 6);
  if (hours > 23 || minutes > 59 || seconds > 59 || b[i + 2] !== 58 || b[i + 5] !== 58) panic();
  return { hours, minutes, seconds };
}
export function intervals(b) {
  bytes(b);
  let i = 0,
    total = 0;
  for (;;) {
    const lo = number(b, i);
    if (b[lo.end] !== 45) panic();
    const hi = number(b, lo.end + 1);
    if (lo.value > hi.value) panic();
    total = checked(total + hi.value - lo.value + 1);
    if (hi.end === b.length) return total;
    if (b[hi.end] !== 44) panic();
    i = hi.end + 1;
  }
}
export function luhn(b, end) {
  bytes(b);
  word(end);
  if (end < 2) return false;
  if (end > b.length) panic();
  let sum = 0,
    double = false;
  while (end) {
    let d = b[--end] - 48;
    if (d < 0 || d > 9) return false;
    if (double && (d *= 2) > 9) d -= 9;
    double = !double;
    sum = (sum + d) % 10;
  }
  return !sum;
}
export function residue(b, seed, modulus) {
  bytes(b);
  word(seed);
  word(modulus);
  if (!modulus) panic();
  let r = seed % modulus || 0;
  for (let i = 0; i < b.length; i++) if (b[i] !== 32) r = checked(10 * r + digit(b[i])) % modulus;
  return r;
}
export function isbn(b) {
  bytes(b);
  let n = 10,
    sum = 0;
  for (let i = 0; i < b.length; i++) {
    if (b[i] === 45) continue;
    const x = n === 1 && b[i] === 88;
    const d = x ? 10 : b[i] - 48;
    if (!n || d < 0 || (d > 9 && !x)) return false;
    sum += n-- * d;
  }
  return !n && !(sum % 11);
}
export function bucket(b, end, back, seed, width) {
  bytes(b);
  word(end);
  word(back);
  word(seed);
  word(width);
  const i = end - back;
  if (i < 0 || i >= b.length || !width) panic();
  return checked(seed + b[i]) % width;
}
export function ledger(b, opening) {
  bytes(b);
  word(opening);
  let closing = opening,
    lowest = opening,
    postings = 0,
    i = 0;
  for (;;) {
    const sign = b[i++],
      { value, end } = number(b, i);
    if (sign !== 43 && sign !== 45) panic();
    closing = checked(sign === 45 ? closing - value : closing + value);
    if (closing < lowest) lowest = closing;
    postings++;
    if (end === b.length) return { closing, lowest, postings };
    if (b[end] !== 44) panic();
    i = end + 1;
  }
}
export function offset(b, at) {
  bytes(b);
  word(at);
  const west = b[at] === 45,
    h = pair(b, at + 1),
    m = pair(b, at + 4);
  if ((!west && b[at] !== 43) || b[at + 3] !== 58 || m > 59 || 60 * h + m > 840) panic();
  return { west, minutes: 60 * h + m };
}
export function date(b, at) {
  bytes(b);
  word(at);
  const year = pair(b, at) * 100 + pair(b, at + 2),
    month = pair(b, at + 5),
    day = pair(b, at + 8);
  const leap = !(year % 4) && (!!(year % 100) || !(year % 400));
  const limit = [0, 31, leap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][month];
  if (!year || b[at + 4] !== 45 || b[at + 7] !== 45 || !day || !(day <= limit)) panic();
  return { year, month, day, leap };
}
