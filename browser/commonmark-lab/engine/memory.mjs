const encoder = new TextEncoder();
export const words = new Uint32Array(2097152);
export function load_word(i) {
  if (i >= words.length) throw RangeError("Arena exhausted");
  return words[i];
}
export function store_word(i, n) {
  if (i >= words.length) throw RangeError("Arena exhausted");
  words[i] = n;
}
export function literal(i, text) {
  const bytes = encoder.encode(text);
  words.set(bytes, i);
  return i + bytes.length;
}
