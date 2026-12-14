self.onmessage = async ({ data: { engine, bytes } }) => {
  try {
    const path = "./" + engine + ".mjs";
    const { run } = await import(path);
    postMessage(run(bytes));
  } catch (error) {
    postMessage({ error: error.message });
  }
};
