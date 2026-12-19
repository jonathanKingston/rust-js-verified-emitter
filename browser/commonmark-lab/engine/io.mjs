// Only UTF-8 transport and storage. The ABI and arena layout live in engine.rs.
export async function bind(words, render) {
  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
  const res = await fetch(new URL("entities.bin", import.meta.url));
  if (!res.ok) throw Error("Dictionary unavailable");
  words.set(new Uint8Array(await res.arrayBuffer()), 2000000);
  return (text) => {
    const input = encoder.encode(text);
    if (input.length > 32768) throw RangeError("Input too large");
    words.set(input, 32);
    const size = render(input.length);
    return decoder.decode(Uint8Array.from(words.subarray(1200000, 1200000 + size)));
  };
}
