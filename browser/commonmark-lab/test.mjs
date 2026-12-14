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
    await status("Exceeds 16 KiB");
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
        const answers = await page.evaluate(
          ({ route, inputs }) =>
            new Promise((resolve, reject) => {
              const worker = new Worker("./worker.mjs", { type: "module" });
              worker.onmessage = ({ data }) => {
                worker.terminate();
                resolve(data.outputs);
              };
              worker.onerror = reject;
              worker.postMessage({ route, inputs });
            }),
          { route, inputs },
        );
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
