const el = (id) => document.getElementById(id);
const labels = {
  emitted: "Emitted JS",
  direct: "Direct Rust Wasm",
  "js-vm": "CM01 · JS VM",
  "wasm-vm": "CM01 · Wasm VM",
  commonmark: "commonmark.js 0.31.2",
  cmark: "cmark 0.31.1 · Wasm",
};
const names = Object.keys(labels);
const groups = ["Same Rust parser and HTML writer", "Reference implementations"];
const format = (n) => Math.round(n).toLocaleString("en-US");
const read = async (path) => {
  const response = await fetch(path);
  if (!response.ok) throw Error("Cannot load " + path);
  return response;
};
const json = async (path) => (await read(path)).json();
const backend = el("backend"),
  example = el("example"),
  input = el("input");
const [cases, spec, receipt] = await Promise.all(["cases.json", "spec.json", "receipt.json"].map(json));
const { results, measurement: m } = receipt;
const limits = await json("limits.json");
const items = cases.concat(spec, limits);
function optionGroup(select, label) {
  const group = document.createElement("optgroup");
  group.label = label;
  select.append(group);
  return group;
}
for (const [i, label] of groups.entries()) {
  const group = optionGroup(backend, label);
  for (const name of i ? names.slice(4) : names.slice(0, 4)) group.append(new Option(labels[name], name));
}
const samples = optionGroup(example, "Synthetic samples");
cases.forEach((x, i) => samples.append(new Option(x.name, i)));
const corpus = optionGroup(example, "CommonMark 0.31.2");
spec.forEach((x, i) => corpus.append(new Option("#" + x.example + " · " + x.section, i + cases.length)));
const scope = optionGroup(example, "Outside the spec corpus");
limits.forEach((x, i) => scope.append(new Option(x.name, i + cases.length + spec.length)));
example.add(new Option("Custom Markdown", "custom"));

function run(route, inputs, signal) {
  return new Promise((resolve, reject) => {
    const worker = new Worker("./worker.mjs", { type: "module" });
    const end = (error, outputs) => {
      clearTimeout(timer);
      worker.terminate();
      if (error) reject(Error(error));
      else resolve(outputs);
    };
    const timer = setTimeout(() => end("Worker time limit reached"), 10000);
    signal?.addEventListener("abort", () => end("Cancelled"), { once: true });
    worker.onmessage = ({ data }) => end(data.error, data.outputs);
    worker.onerror = (e) => end(e.message || "Worker failed");
    worker.postMessage({ route, inputs });
  });
}

let controller, timer;
function render(delay = 0) {
  clearTimeout(timer);
  controller?.abort();
  controller = new AbortController();
  const { signal } = controller;
  const route = backend.value,
    text = input.value;
  const expected = items[example.value]?.html;
  // Textarea.value already has LF line endings. Count the two extra UTF-8
  // bytes per NUL for display only. Send the original value to the worker.
  const bytes = new TextEncoder().encode(text);
  let size = bytes.length;
  for (const byte of bytes) if (byte === 0) size += 2;
  el("size").textContent = format(size) + " B";
  el("pass").textContent = results[route].pass + " / " + spec.length + " spec examples";
  el("html").textContent = "";
  el("expected").hidden = expected === undefined;
  el("answer").textContent = expected ?? "";
  const status = el("status");
  status.className = "";
  if (bytes.length > 32768 || size > 16384) {
    status.textContent = bytes.length > 32768 ? "Exceeds 32 KiB raw" : "Exceeds 16 KiB normalized";
    return;
  }
  status.textContent = "Rendering…";
  timer = setTimeout(async () => {
    try {
      const [actual] = await run(route, [text], signal);
      if (signal.aborted) return;
      el("html").textContent = actual;
      const miss = expected !== undefined && actual !== expected;
      status.textContent =
        expected === undefined ? "Rendered" : miss ? "Differs from expected" : "Exact match";
      if (miss) status.className = "miss";
      el("expected").open = miss;
    } catch (e) {
      if (!signal.aborted) status.textContent = e.message;
    }
  }, delay);
}
function select() {
  if (example.value !== "custom") input.value = items[example.value].markdown;
  render();
}
example.onchange = select;
backend.onchange = () => render();
input.oninput = () => {
  example.value = "custom";
  render(150);
};
el("next").onclick = () => {
  const offset = cases.length + spec.length;
  example.value =
    offset + (Number(example.value) >= offset ? (Number(example.value) - offset + 1) % limits.length : 0);
  select();
};
select();

function table() {
  const rows = el("rows");
  rows.replaceChildren();
  for (const [index, route] of names.entries()) {
    if (index === 0 || index === 4) {
      const row = rows.insertRow();
      row.className = "group";
      const th = document.createElement("th");
      th.colSpan = 7;
      th.textContent = groups[index === 0 ? 0 : 1];
      row.append(th);
    }
    const { pass, total, medianFirstMs, medianDocsPerSecond } = results[route];
    const bytes = receipt.bytes[route][el("cost").value];
    const row = rows.insertRow();
    const th = document.createElement("th");
    th.scope = "row";
    th.textContent = labels[route];
    row.append(th);
    const values = [
      pass + " / " + total,
      format(bytes.raw),
      format(bytes.gzip9),
      format(bytes.br11),
      medianFirstMs.toFixed(1),
      format(medianDocsPerSecond),
    ];
    values.forEach((value, i) => {
      const cell = row.insertCell();
      cell.dataset.name = rows.closest("table").tHead.rows[0].cells[i + 1].textContent;
      cell.textContent = value;
    });
  }
}
table();
el("cost").onchange = table;
el("environment").textContent =
  "Recorded " +
  m.dateUTC.slice(0, 10) +
  " · Chromium " +
  m.browser +
  " · " +
  m.cpu +
  " · " +
  m.platform.join(" ") +
  " · Median of " +
  m.rounds +
  " rounds over loopback gzip.";
el("verify").onclick = async () => {
  el("verify").disabled = true;
  const checked = el("checked");
  try {
    for (const route of names) {
      checked.textContent = "Checking " + labels[route] + "…";
      const outputs = await run(
        route,
        spec.map((x) => x.markdown),
      );
      const misses = spec.filter((x, i) => x.html !== outputs[i]).map((x) => x.example);
      if (JSON.stringify(misses) !== JSON.stringify(results[route].misses))
        throw Error(
          labels[route] + " differs from receipt: " + (spec.length - misses.length) + " / " + spec.length,
        );
    }
    checked.textContent = "All six reproduced their recorded pass and failure sets.";
  } catch (e) {
    checked.textContent = e.message;
  } finally {
    el("verify").disabled = false;
  }
};
el("rust").textContent = await (await read("engine.rs")).text();
el("writer").textContent = await (await read("renderer.rs")).text();
