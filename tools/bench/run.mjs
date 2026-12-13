// Compare what the default emitter and the shared Core IR -> Oxc backend ship:
// bytes (raw, gzip, minified + gzip) and Chromium timings for TodoMVC and the
// Markdown scanner. Each variant is a folder holding the built modules.
//
//   node tools/bench/run.mjs --chrome PATH [--no-sandbox] [--rounds 15] [--n 100]
//     --variant default=DIR --variant shared=DIR [--json out.json] [--markdown out.md]
//
// A variant folder must contain todo-app.mjs and scanner.mjs; it may contain
// counter.mjs. Rounds alternate between variants, each in a fresh tab, and the
// report gives medians. Timings are for comparison on one machine, not absolutes.
import { spawn, spawnSync } from "node:child_process";
import { createServer } from "node:http";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, existsSync, writeFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import { tmpdir } from "node:os";
import { extname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { Cdp } from "../browser_completion.mjs";
import { scannerConsistency } from "./consistency.mjs";

const repo = fileURLToPath(new URL("../../", import.meta.url));
const args = process.argv.slice(2);
const opt = { rounds: 15, n: 100, variants: [], noSandbox: false };
while (args.length) {
  const a = args.shift();
  if (a === "--chrome") opt.chrome = args.shift();
  else if (a === "--no-sandbox") opt.noSandbox = true;
  else if (a === "--rounds") opt.rounds = Number(args.shift());
  else if (a === "--n") opt.n = Number(args.shift());
  else if (a === "--json") opt.json = args.shift();
  else if (a === "--markdown") opt.markdown = args.shift();
  else if (a === "--variant") {
    const [name, dir] = args.shift().split("=");
    opt.variants.push({ name, dir: resolve(dir) });
  } else throw Error("unknown argument " + a);
}
if (!opt.chrome || opt.variants.length < 1) throw Error("usage: see the header of tools/bench/run.mjs");

// ---- sizes ---------------------------------------------------------------
const esbuild = join(repo, "node_modules/.bin/esbuild");
function minify(file) {
  const r = spawnSync(esbuild, [file, "--bundle", "--minify", "--format=esm", "--target=es2024",
    "--log-level=error"], { maxBuffer: 1 << 26 });
  if (r.status !== 0) throw Error("esbuild failed on " + file + "\n" + r.stderr);
  return r.stdout;
}
function bundle(file) {
  const r = spawnSync(esbuild, [file, "--bundle", "--format=esm", "--target=es2024",
    "--log-level=error"], { maxBuffer: 1 << 26 });
  if (r.status !== 0) throw Error("esbuild failed on " + file + "\n" + r.stderr);
  return r.stdout;
}
const gz = b => gzipSync(b, { level: 9 }).length;
function sizes(dir) {
  const out = {};
  for (const name of ["todo-app.mjs", "counter.mjs", "scanner.mjs"]) {
    const file = join(dir, name);
    if (!existsSync(file)) continue;
    // Bundle first so a module's runtime imports (scalar.mjs etc.) count.
    const raw = bundle(file), min = minify(file);
    out[name] = { raw: raw.length, gzip: gz(raw), min: min.length, min_gzip: gz(min) };
  }
  return out;
}

// ---- sites ---------------------------------------------------------------
function stage(variant) {
  const site = mkdtempSync(join(tmpdir(), `bench-${variant.name}-`));
  mkdirSync(join(site, "browser/todo"), { recursive: true });
  for (const f of ["index.html", "app.css"]) cpSync(join(repo, "browser/todo", f), join(site, "browser/todo", f));
  for (const f of ["todomvc-common/base.css", "todomvc-app-css/index.css"]) {
    cpSync(join(repo, "node_modules", f), join(site, "node_modules", f));
  }
  cpSync(variant.dir, join(site, "dist"), { recursive: true });
  mkdirSync(join(site, "bench"));
  cpSync(join(repo, "tools/bench/todo.html"), join(site, "bench/todo.html"));
  return site;
}
const types = { ".html": "text/html", ".mjs": "text/javascript", ".js": "text/javascript", ".css": "text/css" };
function serve(sites) {
  const server = createServer((req, res) => {
    const url = new URL(req.url, "http://x");
    const [, name, ...rest] = url.pathname.split("/");
    const root = sites[name];
    let path = root && resolve(root, rest.join("/"));
    if (path && url.pathname.endsWith("/")) path = join(path, "index.html");
    if (!path || !path.startsWith(root) || !existsSync(path)) { res.writeHead(404).end(); return; }
    res.writeHead(200, { "content-type": types[extname(path)] ?? "application/octet-stream",
      "cache-control": "no-store" });
    res.end(readFileSync(path));
  });
  return new Promise(r => server.listen(0, "127.0.0.1", () => r(server)));
}

// ---- browser -------------------------------------------------------------
const pause = ms => new Promise(r => setTimeout(r, ms));
async function chrome() {
  const profile = mkdtempSync(join(tmpdir(), "bench-profile-"));
  const child = spawn(opt.chrome, ["--headless", "--disable-gpu", "--no-first-run",
    "--no-default-browser-check", "--remote-debugging-address=127.0.0.1", "--remote-debugging-port=0",
    `--user-data-dir=${profile}`, ...(opt.noSandbox ? ["--no-sandbox"] : []), "about:blank"],
    { stdio: "ignore" });
  let port, path;
  for (let i = 0; i < 400 && !port; i++) {
    try { [port, path] = readFileSync(join(profile, "DevToolsActivePort"), "utf8").trim().split("\n"); }
    catch { await pause(25); }
  }
  if (!port) throw Error("Chrome did not start");
  const ws = new WebSocket(`ws://127.0.0.1:${port}${path}`);
  await new Promise((ok, err) => { ws.addEventListener("open", ok, { once: true });
    ws.addEventListener("error", err, { once: true }); });
  return { cdp: new Cdp(ws), child, ws };
}
async function round(cdp, url, params) {
  const { targetId } = await cdp.send("Target.createTarget", { url: "about:blank" });
  const { sessionId } = await cdp.send("Target.attachToTarget", { targetId, flatten: true });
  const send = (m, p) => cdp.send(m, p, sessionId);
  await send("Page.enable");
  await send("Page.navigate", { url });
  for (let i = 0; ; i++) {
    const { result } = await send("Runtime.evaluate", { expression: "document.querySelector('#result')?.textContent" });
    if (result.value === "READY") break;
    if (i > 400) throw Error("bench page did not load: " + result.value);
    await pause(25);
  }
  const { result, exceptionDetails } = await send("Runtime.evaluate", {
    expression: `runBench(${JSON.stringify(params)})`, awaitPromise: true, returnByValue: true });
  await cdp.send("Target.closeTarget", { targetId });
  if (exceptionDetails) throw Error(JSON.stringify(exceptionDetails));
  return result.value;
}
const median = xs => { const s = [...xs].sort((a, b) => a - b); const m = s.length >> 1;
  return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2; };

const sites = Object.fromEntries(opt.variants.map(v => [v.name, stage(v)]));
const server = await serve(sites);
const { cdp, child, ws } = await chrome();
const samples = Object.fromEntries(opt.variants.map(v => [v.name, []]));
const checkScanner = scannerConsistency();
try {
  // One untimed warm-up round per variant, then alternate.
  for (let r = -1; r < opt.rounds; r++) {
    for (const v of r % 2 ? opt.variants : [...opt.variants].reverse()) {
      const url = `http://127.0.0.1:${server.address().port}/${v.name}/bench/todo.html`;
      const value = await round(cdp, url, { n: opt.n, scannerModule: "../dist/scanner.mjs" });
      checkScanner(v.name, value.scanner_headings);
      if (r >= 0) samples[v.name].push(value);
    }
  }
} finally {
  ws.close(); child.kill(); server.close();
}
const version = spawnSync(opt.chrome, ["--version"], { encoding: "utf8" }).stdout.trim();
const report = { chrome: version, rounds: opt.rounds, n: opt.n, variants: {} };
for (const v of opt.variants) {
  const keys = Object.keys(samples[v.name][0]);
  report.variants[v.name] = {
    sizes: sizes(v.dir),
    timings: Object.fromEntries(keys.map(k => [k, median(samples[v.name].map(s => s[k]))])),
  };
}
if (opt.json) writeFileSync(opt.json, JSON.stringify(report, null, 2) + "\n");

// ---- markdown --------------------------------------------------------------
const names = opt.variants.map(v => v.name);
const lines = [];
const ratio = (a, b) => (b / a).toFixed(2) + "×";
lines.push(`| Module | Measure | ${names.join(" | ")}${names.length === 2 ? " | shared / default |" : " |"}`);
lines.push(`|---|---|${names.map(() => "---:").join("|")}|${names.length === 2 ? "---:|" : ""}`);
const modules = Object.keys(report.variants[names[0]].sizes);
for (const m of modules) for (const k of ["raw", "gzip", "min", "min_gzip"]) {
  const vals = names.map(n => report.variants[n].sizes[m]?.[k]);
  if (vals.some(x => x === undefined)) continue;
  lines.push(`| ${m} | ${k.replace("_", " + ")} bytes | ${vals.join(" | ")} |${names.length === 2 ? ` ${ratio(vals[0], vals[1])} |` : ""}`);
}
lines.push("");
lines.push(`| Step (median of ${opt.rounds}) | ${names.join(" | ")}${names.length === 2 ? " | shared / default |" : " |"}`);
lines.push(`|---|${names.map(() => "---:").join("|")}|${names.length === 2 ? "---:|" : ""}`);
for (const k of Object.keys(report.variants[names[0]].timings)) {
  if (k === "scanner_headings") continue;
  const vals = names.map(n => report.variants[n].timings[k]);
  const unit = k.endsWith("per_s") ? "MiB/s" : "ms";
  lines.push(`| ${k} (${unit}) | ${vals.map(x => x.toFixed(unit === "ms" ? 1 : 0)).join(" | ")} |${names.length === 2 ? ` ${ratio(vals[0], vals[1])} |` : ""}`);
}
const md = lines.join("\n") + "\n";
if (opt.markdown) writeFileSync(opt.markdown, md);
process.stdout.write(`${report.chrome}, ${opt.rounds} rounds, ${opt.n} todos\n\n` + md);
