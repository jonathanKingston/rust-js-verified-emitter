// CM01 is trusted local build output. No uploaded programs.
import { execute } from "./runtime.mjs";

export async function load(url) {
  const response = await fetch(url);
  if (!response.ok) throw Error("Program unavailable");
  const bytes = new Uint8Array(await response.arrayBuffer());
  const view = new DataView(bytes.buffer);
  if (view.getUint32(0) !== 0x434d3031 || bytes.length > 65536) throw Error("Program version");
  const entry = view.getUint16(4, true);
  let words, regs, run;
  if (WASM) {
    const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL("vm.wasm", import.meta.url)));
    const vm = instance.exports,
      buffer = vm.memory.buffer;
    words = new Uint32Array(buffer, vm.WORDS.value, 2097152);
    regs = new Float64Array(buffer, vm.REGISTERS.value, 256);
    new Uint8Array(buffer, vm.CODE.value, 65536).set(bytes);
    run = () => vm.run(entry, 0, 0);
  } else {
    words = new Uint32Array(2097152);
    regs = new Float64Array(256);
    run = () => execute(bytes, entry, regs, words);
  }
  return {
    words,
    render(n) {
      regs[5] = n;
      if (!run()) throw Error("Rust panic or VM limit");
      return regs[0];
    },
  };
}
