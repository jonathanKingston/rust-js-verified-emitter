import { chromium } from "playwright";
import { createServer } from "node:http";
import { gzipSync } from "node:zlib";
import { readFileSync, writeFileSync } from "node:fs";
import { cpus, platform, arch, release } from "node:os";
import assert from "node:assert/strict";
import { site, cases, spec, limits, routes, parity, delivery, runtimeFile } from "./check.mjs";

const { inputs, expected, summary } = parity();
const names = Object.keys(routes);
const report = {
  references: { commonmark: "0.31.2", cmark: "0.31.1", spec: "0.31.2" },
  emitterBase: "09905f641209c2dae30dbc1c5085dda7802e3bd2",
  program: "CM01 demo extension",
  interpreterBase: "62c16beb92b83f68c9924c5bb05eff1d684e1c0a",
  native: summary,
  ...delivery(),
  results: {},
};
const log = [];
const assets = new Map(
  Object.keys(report.files).map((path) => ["/" + path, gzipSync(readFileSync(site + path), { level: 9 })]),
);
const server = createServer((req, res) => {
  if (req.url === "/") return res.end("<!doctype html><title>Benchmark</title>");
  if (!assets.has(req.url)) {
    res.writeHead(404);
    return res.end();
  }
  const mime = req.url.endsWith(".mjs")
    ? "text/javascript"
    : req.url.endsWith(".wasm")
      ? "application/wasm"
      : "application/octet-stream";
  log.push(req.url.slice(1));
  res.writeHead(200, {
    "Content-Type": mime,
    "Content-Encoding": "gzip",
    "Cache-Control": runtimeFile(req.url.slice(1)) ? "public,max-age=3600" : "no-store",
  });
  res.end(assets.get(req.url));
});
await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
const browser = await chromium.launch();
const rounds = 5,
  copies = 20;
report.measurement = {
  dateUTC: new Date().toISOString(),
  browser: browser.version(),
  node: process.version,
  platform: [platform(), release(), arch()],
  cpu: cpus()[0].model,
  rounds,
  copies,
  documents: cases.length,
  first: cases[0].name,
  inputBytes: cases.reduce((n, x) => n + Buffer.byteLength(x.markdown), 0),
  htmlBytes: cases.reduce((n, x) => n + Buffer.byteLength(x.html), 0),
  transport:
    "Loopback gzip9, fresh context, worker creation through first HTML reply. Warm batches include worker messages. No DOM or equality checks timed.",
};
try {
  for (let r = 0; r < rounds; r++) {
    for (let j = 0; j < names.length; j++) {
      const route = names[(j + r) % names.length];
      const entry = (report.results[route] ??= { firstMs: [], docsPerSecond: [] });
      const context = await browser.newContext();
      const page = await context.newPage();
      await page.goto("http://127.0.0.1:" + server.address().port + "/");
      log.length = 0;
      const sample = await page.evaluate(
        async ({ route, cases, copies }) => {
          const docs = cases.map((x) => x.markdown);
          const answers = cases.map((x) => x.html);
          const repeated = Array.from({ length: copies }, () => docs).flat();
          const start = performance.now();
          const w = (window.worker = new Worker("./worker.mjs", { type: "module" }));
          const run = (window.run = (inputs) =>
            new Promise((resolve, reject) => {
              const timeout = setTimeout(() => reject(Error("worker timeout")), 20000);
              w.onerror = (e) => reject(Error(e.message));
              w.onmessage = ({ data }) => {
                const end = performance.now();
                clearTimeout(timeout);
                if (data.error) reject(Error(data.error));
                else resolve({ end, outputs: data.outputs });
              };
              w.postMessage({ route, inputs });
            }));
          function check({ outputs }, n) {
            if (outputs.length !== n || outputs.some((x, i) => x !== answers[i % answers.length]))
              throw Error("Matched output changed on " + route);
          }
          const first = await run(docs.slice(0, 1));
          check(first, 1);
          check(await run(repeated), repeated.length);
          const before = performance.now();
          const warm = await run(repeated);
          check(warm, repeated.length);
          return {
            firstMs: first.end - start,
            docsPerSecond: (1000 * repeated.length) / (warm.end - before),
          };
        },
        { route, cases, copies },
      );
      assert.deepEqual([...log].sort(), [...routes[route]].sort());
      for (const [key, value] of Object.entries(sample)) entry[key].push(+value.toFixed(3));
      if (!r) {
        const outputs = await page.evaluate(async (inputs) => (await window.run(inputs)).outputs, inputs);
        assert.deepEqual(
          outputs.slice(0, cases.length),
          cases.map((x) => x.html),
        );
        if (!["cmark", "commonmark"].includes(route)) assert.deepEqual(outputs, expected);
        entry.misses = spec.filter((x, i) => x.html !== outputs[i + cases.length]).map((x) => x.example);
        entry.additionalMismatches = limits
          .filter((x, i) => x.html !== outputs[cases.length + spec.length + i])
          .map((x) => x.name);
        assert.deepEqual(
          entry.additionalMismatches,
          ["commonmark", "cmark"].includes(route) ? [] : limits.map((x) => x.name),
        );
        entry.pass = spec.length - entry.misses.length;
        entry.total = spec.length;
        console.log(route, entry.pass, "/", entry.total);
      }
      // Make only VM assets cacheable. A fresh worker must fetch all
      // remaining files again and deliver the same first document.
      log.length = 0;
      const second = await page.evaluate(
        ({ route, text }) =>
          new Promise((resolve, reject) => {
            const worker = new Worker("./worker.mjs", { type: "module" });
            const timer = setTimeout(() => reject(Error("second worker timeout")), 20000);
            worker.onmessage = ({ data }) => {
              clearTimeout(timer);
              worker.terminate();
              resolve(data.outputs);
            };
            worker.onerror = (e) => reject(Error(e.message));
            worker.postMessage({ route, inputs: [text] });
          }),
        { route, text: cases[0].markdown },
      );
      assert.deepEqual(second, [cases[0].html]);
      assert.deepEqual([...log].sort(), routes[route].filter((p) => !runtimeFile(p)).sort());
      entry.vmCachedRequests = [...log].sort();
      await context.close();
    }
  }
  for (const entry of Object.values(report.results)) {
    const median = (values) => [...values].sort((a, b) => a - b)[Math.floor(values.length / 2)];
    entry.medianFirstMs = median(entry.firstMs);
    entry.medianDocsPerSecond = median(entry.docsPerSecond);
  }
  for (const path of ["receipt.json", site + "receipt.json"])
    writeFileSync(path, JSON.stringify(report, null, 2) + "\n");
} finally {
  await browser.close();
  server.close();
}
