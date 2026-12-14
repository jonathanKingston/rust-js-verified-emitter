import { chromium } from "playwright";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { cases, spec, limits, routes, site, delivery, parity } from "./check.mjs";

const url = new URL(process.argv[2] ?? "http://127.0.0.1:8754/commonmark-lab/");
const report = JSON.parse(readFileSync(site + "receipt.json"));
const { inputs, expected, summary } = parity();
assert.deepEqual(report.native, summary);
for (const [key, value] of Object.entries(delivery())) assert.deepEqual(report[key], value);

for (const route of ["emitted", "js-vm"]) {
  for (const path of routes[route]) {
    assert.ok(!path.endsWith(".wasm"));
    if (path.endsWith(".mjs")) assert.doesNotMatch(readFileSync(site + path, "utf8"), /WebAssembly/);
  }
}
// Bypass the editor for byte-exact inputs. A textarea folds CRLF before
// the worker sees it. Keep each intentional trap in its own fresh worker.
function replay(page, route, inputs) {
  return page.evaluate(
    ({ route, inputs }) =>
      new Promise((resolve, reject) => {
        const worker = new Worker("./worker.mjs", { type: "module" });
        const timer = setTimeout(() => {
          worker.terminate();
          reject(Error(route + " timed out"));
        }, 20000);
        worker.onmessage = ({ data }) => {
          clearTimeout(timer);
          worker.terminate();
          resolve(data);
        };
        worker.onerror = (event) => {
          clearTimeout(timer);
          worker.terminate();
          reject(Error(event.message));
        };
        worker.postMessage({ route, inputs });
      }),
    { route, inputs },
  );
}

const normalizedErrors = {
  emitted: "Error: Rust panic",
  direct: "RuntimeError: unreachable",
  "js-vm": "Error: Rust panic or VM limit",
  "wasm-vm": "Error: Rust panic or VM limit",
};
async function checkBoundaries(page, route) {
  assert.ok(routes[route].includes("entities.bin"));
  assert.ok(report.results[route].vmCachedRequests.includes("entities.bin"));
  assert.deepEqual(
    await replay(page, route, [
      "\r\n".repeat(10000),
      "\0".repeat(5461),
      "\r\n".repeat(16384),
      "\t".repeat(16384),
    ]),
    { outputs: ["", "<p>" + "\ufffd".repeat(5461) + "</p>\n", "", ""] },
    route,
  );
  assert.deepEqual(await replay(page, route, ["\0".repeat(5462)]), { error: normalizedErrors[route] }, route);
  assert.deepEqual(
    await replay(page, route, ["\r\n".repeat(16385)]),
    { error: "RangeError: Input too large" },
    route,
  );
}

const browser = await chromium.launch();
try {
  for (const mobile of [false, true]) {
    const page = await browser.newPage(
      mobile
        ? { viewport: { width: 375, height: 812 }, isMobile: true, hasTouch: true }
        : { viewport: { width: 1280, height: 900 } },
    );
    const errors = [];
    page.on("pageerror", (error) => errors.push(error.message));
    page.on("console", (msg) => {
      if (msg.type() === "error") errors.push(msg.text());
    });
    page.on("request", (req) => {
      if (!req.url().startsWith(url.href)) errors.push(req.url());
    });
    await page.goto(url.href);
    const status = async (text) =>
      page.waitForFunction((s) => document.getElementById("status").textContent === s, text);
    await status("Exact match");
    assert.equal(await page.textContent("#html"), cases[0].html);
    assert.equal(await page.textContent("#rust"), readFileSync("engine/engine.rs", "utf8"));
    assert.equal(await page.textContent("#writer"), readFileSync("renderer.rs", "utf8"));
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
    await page.screenshot({
      path: "../../target/commonmark/" + (mobile ? "mobile" : "desktop") + ".png",
      fullPage: true,
    });
    assert.ok(
      (await page.textContent("#results")).includes(
        report.files["entities.bin"].br11.toLocaleString("en-US") + " Brotli 11 bytes",
      ),
    );
    await page.click("#next");
    await status("Differs from expected");
    const mismatch = limits[0];
    assert.equal(await page.inputValue("#input"), mismatch.markdown);
    assert.equal(await page.textContent("#answer"), mismatch.html);
    assert.equal(await page.locator("#answer").isVisible(), true);
    await page.selectOption("#backend", "cmark");
    await status("Exact match");
    assert.equal(await page.textContent("#html"), mismatch.html);
    const payload =
      '<script>window.executed=true</script>\n\n<img src="https://example.invalid/load">\n\n<a href="/leave">link</a>\n';
    await page.fill("#input", payload);
    for (const name of Object.keys(routes)) {
      await page.selectOption("#backend", name);
      await status("Rendered");
      assert.equal(await page.inputValue("#input"), payload);
      assert.ok((await page.textContent("#html")).includes("<script>"));
      assert.equal(await page.locator("#html *").count(), 0);
      assert.equal(await page.evaluate(() => window.executed), undefined);
      assert.equal(page.url(), url.href);
    }
    await page.fill("#input", "😀".repeat(4097));
    await status("Exceeds 16 KiB normalized");
    await page.fill("#input", "a".repeat(32770));
    await status("Exceeds 32 KiB raw");
    await page.locator("#input").evaluate((input) => {
      input.value = "\0".repeat(5462);
      input.dispatchEvent(new Event("input"));
    });
    for (const route of Object.keys(normalizedErrors)) {
      await page.selectOption("#backend", route);
      await status("Exceeds 16 KiB normalized");
      assert.equal(await page.textContent("#size"), "16,386 B");
      assert.equal(await page.textContent("#html"), "");
    }
    await page.selectOption("#example", "2");
    await status("Exact match");
    const vm = page.locator("#rows tr").nth(3).locator("td").nth(1);
    await page.selectOption("#cost", "vmCached");
    assert.equal(await vm.textContent(), report.bytes["js-vm"].vmCached.raw.toLocaleString("en-US"));
    await page.click("#verify");
    await page.waitForFunction(() => document.querySelector("#checked").textContent.startsWith("All six"));
    if (!mobile) {
      // Verify both JS-only paths can run with WebAssembly unavailable in the worker.
      await page.route("**/worker.mjs", async (intercept) => {
        await intercept.fulfill({
          contentType: "text/javascript",
          body:
            "Object.defineProperty(globalThis,'WebAssembly',{value:undefined});\n" +
            readFileSync(site + "worker.mjs", "utf8"),
        });
      });
      for (const route of ["emitted", "js-vm", "direct", "wasm-vm", "commonmark", "cmark"]) {
        if (route === "direct") await page.unroute("**/worker.mjs");
        if (route in normalizedErrors) await checkBoundaries(page, route);
        const { outputs: answers, error } = await replay(page, route, inputs);
        assert.equal(error, undefined, route);
        if (["cmark", "commonmark"].includes(route))
          assert.deepEqual(
            answers.slice(0, cases.length + spec.length + limits.length),
            [...cases, ...spec, ...limits].map((x) => x.html),
          );
        else assert.deepEqual(answers, expected);
      }
    }
    assert.deepEqual(errors, []);
    console.log(mobile ? "Mobile" : "Desktop", "passed", page.url());
    await page.close();
  }
} finally {
  await browser.close();
}
