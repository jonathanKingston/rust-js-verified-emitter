const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL("direct.wasm", import.meta.url)));
const { memory, INPUT, step } = instance.exports;

function call(bytes, index, span) {
  if (bytes.length > 16384) throw RangeError("Input too large");
  new Uint8Array(memory.buffer, INPUT.value, bytes.length).set(bytes);
  const offset = step(bytes.length, index, span);
  const [kind, start, end, next, arg] = new Uint32Array(memory.buffer, offset, 5);
  return { kind, start, end, next, arg };
}

export const api = {
  block: (b) => call(b, 0, false),
  inline: (b, i) => call(b, i, true),
};
