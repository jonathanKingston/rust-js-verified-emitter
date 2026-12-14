// One trusted route per worker. Only strings cross back into the page.
self.onmessage = async ({ data: { route, inputs } }) => {
  try {
    if (!["emitted", "direct", "js-vm", "wasm-vm", "commonmark", "cmark"].includes(route))
      throw Error("Unknown renderer");
    const { default: render } = await import("./" + route + ".mjs");
    postMessage({ outputs: inputs.map(render) });
  } catch (e) {
    postMessage({ error: String(e) });
  }
};
