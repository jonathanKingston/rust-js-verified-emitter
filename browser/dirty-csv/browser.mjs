import assert from "node:assert/strict";
import { once } from "node:events";
import { readFileSync, writeFileSync, readdirSync } from "node:fs";
import { createServer } from "node:http";
import { createHash } from "node:crypto";
import { cpus, release } from "node:os";
import { gzipSync, brotliCompressSync, constants } from "node:zlib";
import { chromium } from "playwright";
import { sample, workload } from "./inputs.mjs";
import { run } from "./assets/emitted.mjs";
import { run as papa } from "./assets/papa.mjs";

const names = ["emitted", "direct", "jsvm", "wasmvm", "papa"];
const shell = ["index.html", "assets/app.mjs", "assets/style.css"];
const files = new Map(
  [...readdirSync("assets").map((x) => "assets/" + x), "index.html"].map((file) => [
    file,
    readFileSync(file),
  ]),
);
const gzip = (b) => gzipSync(b, { level: 9 });
const hash = (b) => createHash("sha256").update(b).digest("hex");
const parts = Object.fromEntries(
  [...files].map(([file, b]) => [
    file,
    {
      sha256: hash(b),
      sizes: [
        b.length,
        gzip(b).length,
        brotliCompressSync(b, { params: { [constants.BROTLI_PARAM_QUALITY]: 11 } }).length,
      ],
    },
  ]),
);
const sizes = (list) => [0, 1, 2].map((i) => list.reduce((sum, key) => sum + parts[key].sizes[i], 0));
const requests = [];
const compressed = new Map([...files].map(([file, b]) => [file, gzip(b)]));
const server = createServer((req, res) => {
  const file = req.url.split("?")[0].slice(1) || "index.html";
  requests.push(file);
  const body =
    file === "blank"
      ? Buffer.from("<!doctype html>")
      : ["csv.rs", "receipt.json"].includes(file)
        ? readFileSync(file)
        : files.get(file);
  if (!body) return res.writeHead(404).end();
  const type = {
    mjs: "text/javascript",
    css: "text/css",
    wasm: "application/wasm",
    bin: "application/octet-stream",
    html: "text/html",
    blank: "text/html",
    rs: "text/plain",
    json: "application/json",
  }[file.split(".").at(-1)];
  res.writeHead(200, {
    "Content-Type": type,
    "Content-Encoding": "gzip",
    "Cache-Control": "public,max-age=3600",
  });
  res.end(compressed.get(file) ?? gzip(body));
});
server.listen(0, "127.0.0.1");
await once(server, "listening");
const url = "http://127.0.0.1:" + server.address().port + "/";
const browser = await chromium.launch();
const machine = [
  cpus()[0].model,
  process.platform,
  release(),
  process.arch,
  "Chromium " + browser.version(),
].join(" · ");
const source = Buffer.from(workload());
const expected = run(source);
assert.deepEqual(papa(source), expected);
assert.equal(expected.rows.length, 769);
assert.equal(expected.issues.length, 256);
const errors = [];
const routes = {};
const median = (list) => [...list].sort((a, b) => a - b)[Math.floor(list.length / 2)];
const round = (n) => Math.round(n * 100) / 100;

async function time(engine) {
  const page = await browser.newPage();
  await page.goto(url + "blank");
  requests.length = 0;
  const sample = await page.evaluate(
    async ({ engine, input, expected }) => {
      const bytes = new Uint8Array(input);
      const start = performance.now();
      const worker = new Worker("./assets/worker.mjs", { type: "module" });
      const times = [];
      for (let i = 0; i < 36; i++) {
        const t = i ? performance.now() : start;
        const data = await new Promise((resolve, reject) => {
          worker.onmessage = (e) => resolve(e.data);
          worker.onerror = reject;
          worker.postMessage({ engine, bytes });
        });
        times.push(performance.now() - t);
        if (JSON.stringify(data) !== expected) throw Error("different result for " + engine);
      }
      worker.terminate();
      return { first: times[0], warm: times.slice(5) };
    },
    { engine, input: [...source], expected: JSON.stringify(expected) },
  );
  const fetched = [...requests].sort();
  assert(fetched.includes("assets/" + engine + ".mjs"));
  if (engine.endsWith("vm")) assert(fetched.includes("assets/csv.bin"));
  await page.close();
  const route = (routes[engine] ??= { fetched, samples: [] });
  assert.deepEqual(fetched, route.fetched);
  const app = await browser.newPage();
  requests.length = 0;
  await app.goto(url + "?fixture=benchmark&backend=" + engine);
  await app.locator("#output").waitFor({ state: "visible", timeout: 5000 });
  sample.page = await app.evaluate(() => performance.getEntriesByName("preview-ready")[0].startTime);
  assert.equal(await app.inputValue("#engine"), engine);
  assert.equal(await app.textContent("#rows"), String(expected.rows.length));
  assert.equal(await app.textContent("#count"), "100 of 256");
  assert.deepEqual([...requests].sort(), [...shell, ...fetched].sort());
  await app.close();
  route.samples.push(sample);
}

async function cached(engine, route) {
  const page = await browser.newPage();
  await page.goto(url + "blank");
  const prime = route.fetched.filter((f) => !route.marginalFiles.includes(f));
  await page.evaluate((list) => Promise.all(list.map(async (f) => (await fetch(f)).arrayBuffer())), prime);
  requests.length = 0;
  const data = await page.evaluate(
    async ({ engine, input }) => {
      const worker = new Worker("./assets/worker.mjs", { type: "module" });
      return new Promise((resolve, reject) => {
        worker.onmessage = (e) => resolve(e.data);
        worker.onerror = reject;
        worker.postMessage({ engine, bytes: new Uint8Array(input) });
      });
    },
    { engine, input: [...source] },
  );
  assert.deepEqual(data, expected);
  assert.deepEqual([...requests].sort(), route.marginalFiles);
  await page.close();
}

async function measure() {
  // Rotate the first route. A fresh browser context isolates every HTTP cache.
  for (let round = 0; round < 5; round++) {
    for (let n = 0; n < names.length; n++) await time(names[(round + n) % names.length]);
  }
  for (const [name, r] of Object.entries(routes)) {
    r.cold = sizes([...shell, ...r.fetched]);
    r.worker = sizes(r.fetched);
    r.marginalFiles = r.fetched.filter(
      (f) => !["assets/worker.mjs", "assets/vm.wasm"].includes(f) && !f.endsWith("-runtime.mjs"),
    );
    r.cached = sizes(r.marginalFiles);
    await cached(name, r);
    r.pageMs = round(median(r.samples.map((s) => s.page)));
    r.firstMs = round(median(r.samples.map((s) => s.first)));
    r.warmMiBs = round((source.length * 1000) / (1024 ** 2 * median(r.samples.flatMap((s) => s.warm))));
    console.log(name, r.cold, r.cached, r.firstMs, r.warmMiBs);
  }
  return {
    machine,
    node: process.version,
    zlib: process.versions.zlib,
    brotli: process.versions.brotli,
    sizeOrder: ["raw", "gzip9", "brotli11"],
    shell,
    parts,
    inputBytes: source.length,
    inputSha256: hash(source),
    outputSha256: hash(JSON.stringify(expected)),
    records: expected.rows.length,
    issues: expected.issues.length,
    timing:
      "Page navigation to preview mark in a separate context. Worker creation to result, then 4 warmups and 31 round trips per context. All samples in ms. Gzip loopback.",
    routes,
  };
}

async function flow(mobile) {
  const page = await browser.newPage(
    mobile
      ? { viewport: { width: 375, height: 812 }, isMobile: true, hasTouch: true }
      : { viewport: { width: 1280, height: 900 } },
  );
  page.setDefaultTimeout(5000);
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("request", (r) => {
    if (!r.url().startsWith(url) || r.method() !== "GET") errors.push(r.url());
  });
  requests.length = 0;
  await page.goto(url);
  const ready = async () => page.locator("#output").waitFor({ state: "visible" });
  const upload = async (text, name = "local.csv") => {
    const chooser = page.waitForEvent("filechooser");
    await page.click("#open");
    await (await chooser).setFiles({ name, mimeType: "text/csv", buffer: Buffer.from(text) });
  };
  const check = async (engine, input) => {
    await ready();
    const data = (engine === "papa" ? papa : run)(Buffer.from(input));
    assert.equal(await page.textContent("#rows"), String(data.rows.length));
    assert.equal(await page.textContent("#flagged"), String(new Set(data.issues.map((i) => i.row)).size));
    const rows = await page
      .locator("#table tr")
      .evaluateAll((rows) => rows.map((row) => [...row.cells].slice(1).map((c) => c.textContent)));
    const width = Math.max(...data.rows.map((r) => r.length));
    assert.deepEqual(
      rows,
      data.rows.map((r) => r.concat(Array(width - r.length).fill("—"))),
    );
    assert.equal(await page.locator("#issues button").count(), data.issues.length);
    assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  };
  await check("emitted", sample);
  assert.deepEqual([...requests].sort(), [...shell, ...routes.emitted.fetched].sort());
  await page.screenshot({ path: "work/" + (mobile ? "mobile" : "desktop") + ".png", fullPage: true });
  await page.locator("#issues button").first().click();
  assert.equal(await page.textContent("tr.focus td:first-child"), "4");
  await page.click("#compare");
  await page.getByText(/Row arrays differ at record 10.*Diagnostics differ at issue 3/).waitFor();
  const valid = 'x,y\r\n"água, ☕","a""b"\r\n1\r\n<img hidden>,z\n';
  for (const engine of names) {
    await page.selectOption("#engine", engine);
    await check(engine, sample);
    await upload(valid);
    await check(engine, valid);
    assert.equal(await page.locator("#table img").count(), 0);
    await page.click("#compare");
    await page.getByText("Row arrays match. Diagnostics match.").waitFor();
    await page.click("#sample");
    await check(engine, sample);
  }
  await upload("x\n".repeat(12) + "a,b");
  await ready();
  await page.click("#next");
  assert.equal(await page.textContent("#range"), "13–13 of 13");
  await page.click("#prev");
  await page.click("#issues button");
  assert.equal(await page.textContent("tr.focus td:first-child"), "13");
  await upload(Buffer.of(255));
  await page.getByText(/Cannot inspect file/).waitFor();
  await upload(Buffer.alloc(262145));
  await page.getByText(/Choose a file up to/).waitFor();
  await page.click("#sample");
  await ready();
  await page.click('a[href="#source"]');
  await page.getByText(/pub fn scan/).waitFor();
  await page.click('a[href="#results"]');
  await page.locator("#metrics tr").nth(4).waitFor();
  assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
  await page.close();
  console.log(mobile ? "Mobile emulation passed" : "Desktop passed");
}
try {
  const receipt = await measure();
  if (process.argv[2] === "--record")
    writeFileSync("receipt.json", JSON.stringify(receipt, null, 2) + "\n");
  const pinned = JSON.parse(readFileSync("receipt.json"));
  for (const key of ["inputSha256", "outputSha256", "parts"]) assert.deepEqual(receipt[key], pinned[key]);
  for (const name of names) {
    for (const key of ["cold", "worker", "cached", "fetched", "marginalFiles"]) {
      assert.deepEqual(receipt.routes[name][key], pinned.routes[name][key]);
    }
  }
  await flow(false);
  await flow(true);
} finally {
  await browser.close();
  server.close();
}
