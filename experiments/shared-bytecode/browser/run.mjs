// Local-only HTTP trace. No interception, preloading or browser cache seeding.
import assert from "node:assert/strict";
import { readFileSync as read, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { gzipSync } from "node:zlib";
import { out, keys as roots } from "../common.mjs";
import { data, screens, expected, verify } from "./fixture.mjs";

const require = createRequire(import.meta.url);
const { chromium } = require("playwright");
const save = (file, obj) => writeFileSync(out(file + ".json"), JSON.stringify(obj, null, 2) + "\n");
const keys = [...roots].sort(),
  native = expected();
const page = read(new URL("page.html", import.meta.url), "utf8");
const modes = [
  "hand",
  "direct",
  "js-base",
  "js-both",
  "wasm-base",
  "wasm-both",
  "one-js-base",
  "one-js-both",
  "one-wasm-base",
  "one-wasm-both",
];
const rounds = 5;
const link = { offline: false, latency: 20, downloadThroughput: 1250000, uploadThroughput: 1250000 };
const sum = (xs) => xs.reduce((x, y) => x + y, 0);
const median = (xs) => +xs.toSorted((a, b) => a - b)[Math.floor(xs.length / 2)].toFixed(2);
function asset(source, type = "text/javascript") {
  return { body: gzipSync(source, { level: 9 }), type, raw: source.length };
}
const file = (name, type) => asset(read(out(name)), type);
const docs = data.map((d) =>
  asset(Buffer.from(page.replace("INPUT_DATA", JSON.stringify(d))), "text/html; charset=utf-8"),
);
const program = file("library.bin", "application/octet-stream");
const packages = {};
for (const mode of modes) {
  const split = /^(js|wasm)-/.test(mode);
  const engine = mode.split("-")[0];
  const files = (packages[mode] = {});
  const entry = file((split ? "app/" : "") + mode + ".mjs");
  for (const folder of ["review", "export"]) {
    files[folder + "/index.mjs"] = entry;
    if (split) files[folder + "/0.bin"] = program;
  }
  if (split) files[engine + ".mjs"] = file(engine + ".mjs");
  if (engine === "wasm") files["w.wasm"] = file("w.wasm", "application/wasm");
}
let current;
const server = createServer((req, res) => {
  const route = req.url.slice(1);
  const trace = current;
  const doc = trace && route === screens[trace.nav].replace("/", "/page.html?");
  const source = doc
    ? docs[trace.nav]
    : trace && Object.hasOwn(packages[trace.mode], route) && packages[trace.mode][route];
  if (!source || req.method !== "GET") {
    res.writeHead(404);
    res.end();
    return;
  }
  const body = source.body,
    socket = req.socket,
    before = socket.bytesWritten;
  const headers = {
    "Content-Type": source.type,
    "Content-Encoding": "gzip",
    "Content-Length": body.length,
    "Cache-Control": doc ? "no-store" : "public,max-age=31536000,immutable",
  };
  if (doc) {
    headers["Cross-Origin-Opener-Policy"] = "same-origin";
    headers["Cross-Origin-Embedder-Policy"] = "require-corp";
  }
  if (doc)
    headers["Content-Security-Policy"] =
      "default-src 'self'; script-src 'self' 'nonce-trace' 'wasm-unsafe-eval'; img-src data:";
  res.writeHead(200, headers);
  res.end(body, () =>
    trace.hits.push({ route, doc, body: body.length, response: socket.bytesWritten - before }),
  );
});
function account(r) {
  const { nav, mode, hits } = current;
  const paths = Object.keys(packages[mode]).filter(
    (k) => !k.includes("/") || k.startsWith(screens[nav].split("/")[0] + "/"),
  );
  const wanted = paths.filter((p) => nav === 0 || (nav === 2 && p.includes("/")));
  const got = hits.filter((h) => !h.doc);
  assert.equal(hits.length, got.length + 1);
  assert.deepEqual(got.map((h) => h.route).sort(), wanted.sort());
  assert.deepEqual(r.resources.map((e) => e.path.slice(1)).sort(), paths.sort());
  for (const e of r.resources) {
    const route = e.path.slice(1),
      f = packages[mode][route];
    assert.equal(e.transfer > 0, wanted.includes(route), route);
    assert.equal(e.encoded, f.body.length, route);
    assert.equal(e.decoded, f.raw, route);
  }
  for (const hit of hits) assert(hit.response > hit.body);
  return {
    bytes: sum(got.map((h) => h.body)),
    assetHTTP: sum(got.map((h) => h.response)),
    allHTTP: sum(hits.map((h) => h.response)),
    requests: got.length,
    useful: r.useful,
    importMs: r.useful - r.start,
  };
}
async function run(browser, mode, round) {
  const context = await browser.newContext({ serviceWorkers: "block" });
  try {
    const tab = await context.newPage();
    tab.on("pageerror", (err) => console.error(err));
    tab.on("console", (msg) => {
      if (msg.text().startsWith("NAV_RESULT ")) current.finish(msg.text().slice(11));
      else console.error(msg.text());
    });
    tab.on("requestfailed", (req) => console.error(req.url(), req.failure()));
    const cdp = await context.newCDPSession(tab);
    await cdp.send("Network.enable");
    await cdp.send("Network.emulateNetworkConditions", link);
    const trace = { mode, round, visits: [] };
    for (const [nav, screen] of screens.entries()) {
      const done = Promise.withResolvers();
      current = { mode, nav, hits: [], finish: done.resolve };
      const url = "http://127.0.0.1:" + server.address().port + "/" + screen.replace("/", "/page.html?");
      const response = await tab.goto(url);
      assert.equal(response.status(), 200, url);
      const timer = setTimeout(() => done.reject(Error("missing page report")), 8000);
      const r = JSON.parse(await done.promise.finally(() => clearTimeout(timer)));
      assert(r.isolated, r.error ?? "missing cross-origin isolation");
      verify(r, native[nav], keys, mode.endsWith("-both"), nav === 2);
      const metrics = account(r);
      trace.visits.push({ ...metrics, hits: current.hits, resources: r.resources });
      if (r.times) {
        trace.times = r.times;
        trace.fallback = r.slow;
      }
    }
    return trace;
  } catch (e) {
    console.error(current);
    throw e;
  } finally {
    current = null;
    await context.close();
  }
}
const samples = [];
const browser = await chromium.launch({ headless: true });
const report = {
  browser: browser.version(),
  playwright: require("playwright/package.json").version,
  node: process.version,
  arch: process.arch,
  link,
  rounds,
  screens,
  documentBytes: docs.map((d) => d.body.length),
  native,
  results: {},
};
try {
  await new Promise((resolve, reject) => server.once("error", reject).listen(0, "127.0.0.1", resolve));
  for (let round = 0; round < rounds; round++) {
    for (let i = 0; i < modes.length; i++) {
      const mode = modes[(i + round) % modes.length];
      samples.push(await run(browser, mode, round));
    }
    console.log("completed round", round + 1);
  }
} finally {
  await browser.close();
  server.close();
}
{
  const results = report.results;
  for (const mode of modes) {
    const runs = samples.filter((t) => t.mode === mode);
    const res = (results[mode] = {});
    for (const key of ["bytes", "assetHTTP", "allHTTP", "requests", "useful", "importMs"]) {
      const rows = runs.map((t) => t.visits.map((v) => v[key]));
      if (!["useful", "importMs"].includes(key)) for (const row of rows) assert.deepEqual(row, rows[0]);
      res[key] = screens.map((_, i) => median(rows.map((row) => row[i])));
      res[key + "Total"] = median(rows.map(sum));
    }
    for (const path of ["times", "fallback"])
      if (runs[0][path]) {
        res[path] = Object.fromEntries(
          ["hot", "other", "mixed"].map((k) => [k, median(runs.map((r) => r[path][k].us))]),
        );
      }
  }
  console.table(
    Object.entries(results).map(([mode, t]) => ({
      mode,
      bytes: t.bytesTotal,
      http: t.assetHTTPTotal,
      ms: t.usefulTotal,
      ...t.times,
      fallback: t.fallback?.mixed,
    })),
  );
}
save("samples", samples);
save("report", report);
