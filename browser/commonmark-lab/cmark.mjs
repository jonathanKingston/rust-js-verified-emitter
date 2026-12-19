// WASI reactor. No filesystem, clock, sockets or streams. The C allocator's
// diagnostic path is unavailable. Supply randomness for libc initialization.
const { instance } = await WebAssembly.instantiateStreaming(fetch(new URL("cmark.wasm", import.meta.url)), {
  wasi_snapshot_preview1: {
    fd_close: () => 8,
    fd_write: () => 8,
    random_get(ptr, len) {
      crypto.getRandomValues(new Uint8Array(memory.buffer, ptr, len));
      return 0;
    },
  },
});
const { memory, malloc, free, cmark_markdown_to_html, _initialize } = instance.exports;
_initialize();
const encoder = new TextEncoder(),
  decoder = new TextDecoder();
export default function render(input) {
  const bytes = encoder.encode(input);
  const ptr = malloc(bytes.length + 1);
  if (!ptr) throw Error("Allocation failed");
  let result;
  try {
    new Uint8Array(memory.buffer, ptr, bytes.length).set(bytes);
    // CMARK_OPT_UNSAFE permits raw HTML and all URL schemes in source.
    result = cmark_markdown_to_html(ptr, bytes.length, 1 << 17);
    if (!result) throw Error("No cmark result");
    const html = new Uint8Array(memory.buffer, result);
    return decoder.decode(html.subarray(0, html.indexOf(0)));
  } finally {
    if (result) free(result);
    free(ptr);
  }
}
