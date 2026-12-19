import { sample, workload } from "./inputs.mjs";

const $ = (id) => document.getElementById(id);
const engine = $("engine");
const file = $("file");
const pageSize = 12;
let bytes,
  result,
  flagged,
  page,
  worker,
  generation = 0;

function add(parent, tag, text) {
  const el = document.createElement(tag);
  el.textContent = text;
  parent.append(el);
  return el;
}
function preview(index, highlight) {
  page = index;
  const first = page * pageSize;
  const rows = result.rows.slice(first, first + pageSize);
  const table = $("table");
  table.replaceChildren();
  const cols = Math.max(0, ...rows.map((r) => r.length));
  rows.forEach((row, i) => {
    const n = first + i + 1;
    const tr = table.insertRow();
    tr.classList.toggle("bad", flagged.has(n));
    tr.classList.toggle("focus", n === highlight);
    const tag = n === 1 ? "th" : "td";
    add(tr, tag, n);
    for (let j = 0; j < Math.min(cols, 24); j++) {
      const value = row[j];
      add(tr, tag, value === undefined ? "—" : value.length > 200 ? value.slice(0, 200) + "…" : value);
    }
  });
  $("range").textContent = rows.length
    ? first +
      1 +
      "–" +
      (first + rows.length) +
      " of " +
      result.rows.length +
      (cols > 24 ? " · first 24 fields" : "")
    : "Empty file";
  $("prev").disabled = !page;
  $("next").disabled = first + pageSize >= result.rows.length;
  table.parentElement.scrollLeft = 0;
  if (highlight) table.querySelector(".focus").scrollIntoView({ block: "center" });
}
$("prev").onclick = () => preview(page - 1);
$("next").onclick = () => preview(page + 1);
function render(data) {
  result = data;
  const { rows, issues } = data;
  flagged = new Set(issues.map((i) => i.row));
  $("rows").textContent = rows.length;
  $("width").textContent = rows[0]?.length ?? 0;
  $("flagged").textContent = flagged.size;
  $("ribbon").replaceChildren();
  const groups = Array.from({ length: Math.min(rows.length, 80) }, () => add($("ribbon"), "i", ""));
  for (const n of flagged) groups[Math.floor(((n - 1) * groups.length) / rows.length)].className = "bad";
  $("count").textContent = issues.length > 100 ? "100 of " + issues.length : issues.length + " found";
  $("issues").textContent = issues.length ? "" : "No issues found.";
  for (const { row, code, actual, expected } of issues.slice(0, 100)) {
    const button = add($("issues"), "button", "");
    add(button, "b", "Row " + row);
    button.append(
      {
        Width: "Expected " + expected + " fields, found " + actual + ".",
        InvalidQuotes: "Unexpected text after a closing quote.",
        StrayQuote: "Quote inside an unquoted field.",
        MissingQuotes: "Missing closing quote at end of file.",
      }[code] ?? code,
    );
    button.onclick = () => preview(Math.floor((row - 1) / pageSize), row);
  }
  $("output").hidden = false;
  preview(0);
  $("compare").textContent = "Compare with " + (engine.value === "papa" ? "emitted JS" : "Papa Parse");
  $("status").textContent = "";
  performance.mark("preview-ready");
}
function parse(name, done, status) {
  worker?.terminate();
  worker = new Worker("./assets/worker.mjs", { type: "module" });
  worker.onerror = () => (status.textContent = "Could not start the parser. Serve this page over HTTP.");
  worker.onmessage = ({ data }) => {
    if (data.error) status.textContent = "Cannot inspect file. " + data.error;
    else done(data);
  };
  worker.postMessage({ engine: name, bytes });
}
function inspect() {
  $("output").hidden = true;
  $("diff").textContent = "";
  if (!bytes) return;
  $("status").textContent = "Reading records…";
  parse(engine.value, render, $("status"));
}
$("compare").onclick = () => {
  $("diff").textContent = "Comparing…";
  parse(
    engine.value === "papa" ? "emitted" : "papa",
    (other) => {
      const summary = ["rows", "issues"].map((key, i) => {
        const label = i ? "Diagnostics" : "Row arrays";
        const a = result[key],
          b = other[key];
        const pos = a.findIndex((value, k) => JSON.stringify(value) !== JSON.stringify(b[k]));
        if (pos < 0 && a.length === b.length) return label + " match.";
        const k = pos < 0 ? a.length : pos;
        return (
          label +
          " differ at " +
          (i ? "issue " : "record ") +
          (k + 1) +
          " (" +
          a.length +
          " vs " +
          b.length +
          " total)."
        );
      });
      $("diff").textContent = summary.join(" ");
    },
    $("diff"),
  );
};
function load(name, data) {
  generation++;
  bytes = data;
  $("name").textContent = name;
  $("meta").textContent = bytes.length.toLocaleString() + " bytes";
  inspect();
}
$("sample").onclick = () => load("Coffee lots · synthetic sample", new TextEncoder().encode(sample));
$("open").onclick = () => file.click();
file.onchange = async () => {
  const item = file.files[0];
  if (!item) return;
  file.value = "";
  const token = ++generation;
  worker?.terminate();
  bytes = null;
  $("output").hidden = true;
  $("name").textContent = item.name;
  $("meta").textContent = "";
  $("status").textContent = "Reading file…";
  if (item.size > 262144) {
    $("status").textContent = "Choose a file up to 256 KiB.";
    return;
  }
  try {
    const data = new Uint8Array(await item.arrayBuffer());
    if (generation === token) load(item.name, data);
  } catch {
    if (generation === token) $("status").textContent = "Cannot read this file.";
  }
};
engine.onchange = inspect;
const params = new URLSearchParams(location.search);
if ([...engine.options].some((option) => option.value === params.get("backend")))
  engine.value = params.get("backend");
if (params.get("fixture") === "benchmark")
  load("Benchmark · synthetic sample", new TextEncoder().encode(workload()));
else $("sample").click();

$("source").ontoggle = async () => {
  if ($("source").open) document.querySelector("pre").textContent = await (await fetch("csv.rs")).text();
};
$("results").ontoggle = async () => {
  if (!$("results").open) return;
  const { routes, machine } = await (await fetch("receipt.json")).json();
  $("metrics").replaceChildren();
  for (const [name, value] of Object.entries(routes)) {
    const tr = $("metrics").insertRow();
    const label = engine.querySelector('[value="' + name + '"]').textContent;
    const link = add(tr.insertCell(), "a", label);
    link.href = "?fixture=benchmark&backend=" + name;
    for (const text of [...value.cold, value.cached[1], value.pageMs, value.firstMs, value.warmMiBs])
      add(tr, "td", text);
  }
  $("machine").textContent = machine;
};
for (const a of document.querySelectorAll("nav a"))
  a.onclick = () => (document.querySelector(a.hash).open = true);
if (["#source", "#results"].includes(location.hash)) document.querySelector(location.hash).open = true;
