export function scan(chunk, phase, headings) {
  if (!(chunk instanceof Uint8Array) || chunk.length > 0xffffffff) {
    throw new TypeError("Expected a Rust byte slice");
  }
  for (const value of [phase, headings]) {
    if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
      throw new RangeError("Expected a Rust u32");
    }
  }
  for (const byte of chunk) {
    if (byte === 10) {
      phase = 0;
      continue;
    }
    if (byte === 35 && phase === 0) {
      phase = 1;
      continue;
    }
    if (byte === 32 && phase === 1) {
      if (headings === 0xffffffff) throw new Error("Rust panic");
      headings++;
    }
    phase = 2;
  }
  return { phase, headings };
}
