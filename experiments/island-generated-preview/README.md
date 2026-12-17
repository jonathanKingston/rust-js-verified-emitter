# Island Routes: generated browser controller

Local source-only preview. The emitted preview runs the same Dijkstra search, terrain maps and controls via Rust and generated browser bindings; it does not load Wasm (the HTML content policy does not grant Wasm compilation). The separate comparison link opens the unmodified direct-Wasm page from the beginning. It does not switch engines in place or transfer marker edits. No deployment route, generated JS/Wasm file, or Lean coverage claim is added.

## Reproduce

Use Rust nightly-2026-11-25, Charon 0.1.336 (`e24d723784bbaf54f33165d3b50ef1fe056de168`), Python 3, Node 24 and Playwright 1.61.1 (Chromium revision 1228). Build the two binaries with `cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen` in a clean host checkout at `4ec706c5b384cfdb6245b71d210e5f0137c1d2c4` (#510 lineage). Run from this directory:

```sh
./stage.sh /path/to/host /path/to/charon /path/to/repo-with-pages-object /tmp/new-island-stage
cd /tmp/new-island-stage
PLAYWRIGHT_MODULE=/path/to/node_modules/playwright node /path/to/experiments/island-generated-preview/tests/chromium.cjs
```

The staging command requires a fresh output directory, regenerates the Rust terrain and host declarations, runs the shared build and `--check`, and validates every output/reference checksum in `generated.sha256`. The optional `VETCH_COMPILER_BIN_DIR` points to binaries built in a different target directory. The reference macOS binary SHA-256 digests are in `toolchain.sha256`; locally rebuilt binaries may differ due to paths/platform/toolchain metadata, but the staged artifact check remains exact.

## Source and API boundary

The AGPLv3 license is in the main repository and in the pinned Pages object (`6051a894bd3478ced6223a2ad62812211d071b62`, `LICENSE.txt`). Original design, terrain formula, control behavior, styles and comparator are from `island-routes/` of that object. The deterministic Python generator packs all 16 original terrain maps into 640 u32 words. Its output matches an independent capture from the original JavaScript formula, and the test checks actual browser SVG through every seed. Running a 16-map table does not add dynamic terrain seed support.

The controller uses typed opaque handles, fixed SVG namespace and element names (rect, circle, polyline, text), fixed attribute keys and textContent, append/replaceChildren/release, exact fixed DOM IDs, viewport geometry, key/client-coordinate reads, listeners, and the generated local word slots. No arbitrary HTML or script input is evaluated. The preview retains the original `route.css`, shared `vetch.css` and `site-header.css`, and the original Vetch wordmark and pod SVGs. Staging uses the existing generated scalar module at `dither/scalar.mjs` of the pinned Pages object. All scripts used by the emitted page are build output; the Node test is test-only.

## Receipt and limits

Exact SVG layers and status matched the original Wasm page in headless Chromium at 390px (touch emulation) and 1280px (desktop). The test performs keyboard start-marker and touch/mouse finish-marker edits, toggles strategy/explored cells, cycles all 16 maps, verifies no third-party requests or Wasm request from emitted cold load, and follows the separate Wasm comparison link. No physical devices or other browsers were checked. A local output-size snapshot (raw bytes, excluding HTML/CSS) is:

| File | Bytes |
| --- | ---: |
| Emitted Rust core and terrain | 81,401 |
| Generated host | 7,450 |
| Shared scalar module | 406 |
| Total emitted load | 89,257 |

The packed terrain table still expands to a large emitted switch. This is a parity candidate, not a size-win claim or a published preview.
