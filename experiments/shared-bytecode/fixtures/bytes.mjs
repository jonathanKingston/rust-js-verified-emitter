export function bytes(b) {
  if (!(b instanceof Uint8Array) || b.length > 0xffffffff) throw TypeError("Expected a Rust byte slice");
}
