import { bind } from "./engine/io.mjs";
const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL("direct.wasm", import.meta.url)));
const { memory, WORDS, render } = instance.exports;
export default await bind(new Uint32Array(memory.buffer, WORDS.value, 2097152), render);
