const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL("direct.wasm", import.meta.url)));
const { a: memory, b: next, c: input } = instance.exports;
const buffer = new Uint8Array(memory.buffer, input, 4096);

export function scan(chunk, at, state) {
  if (at === 0) buffer.set(chunk);
  const n = next(chunk.length, at, state);
  return { end: n >>> 5, state: (n >>> 3) & 3, kind: n & 7 };
}
