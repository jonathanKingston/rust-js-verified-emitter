# Dither and Glitch on the js-dom canvas profiles

This stages the actual Two-ink print and Glitch art pages from Pages commit
`6051a894bd3478ced6223a2ad62812211d071b62`. The two routes have separate
legacy controllers. They share one Rust module and one generated host in
the candidate. No deployment or route default changes.

| Operation | Owner in the staged candidate |
| --- | --- |
| Dither input read, luma, ink colors and output | Rust in `art.rs` with the canvas pixel profile |
| Glitch output, original toggle display and independent export surface | Rust in `art.rs` with the same pixel profile |
| Both PNG actions | Rust calls the canvas download profile, with a 1.5 s URL lifetime or earlier cleanup on pagehide |
| Samples, file selection, decoding, scaling, controls, engine loading, Glitch compositing and filename expression | Existing Pages adapters |
| Dither ink mask and Glitch row recipe | Existing selected engine and its original loader |

The two output modules are generated from the combined profile. Its
component imports are independently checked against js-dom before Charon
extracts the Rust program. The UI boundary targets emitted JavaScript.
Selecting direct Wasm or either VM still changes only the kernel. The
profiling and proof claims for those kernels are unchanged.

## Rebuild and compare

Use the pinned Rust toolchain, Node-independent build tools and the
repository's pinned Charon executable in `CHARON`. Fetch the Pages history
if the commit is missing. Run from the repository root.

```sh
git fetch --no-tags origin gh-pages
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen
export VETCH_EMITTER="$PWD/emitter/target/debug/llbc-emit-js"
python3 tools/stage_canvas_art.py
python3 tools/stage_canvas_art.py --check
```

The stage contains `baseline/`, `candidate/` and `receipt.json` under
`target/canvas-art/`. The receipt distinguishes generated modules from
the two linked legacy scripts and records file hashes. The existing scalar
runtime is pinned by SHA-256. Only the pinned page scripts are supported.
The linker replaces their canvas call sites with ES imports, byte views and
Rust export calls. It preserves the other JS, including the original
engine selection and upload error handling. The archived kernel sources
and historical measurements on the pages remain unchanged.

Run the optional Chromium test with Python 3.12 or newer.

```sh
python3 -m venv target/check-env
target/check-env/bin/python -m pip install playwright==1.61.0 pillow==11.3.0
target/check-env/bin/python -m playwright install chromium
target/check-env/bin/python tools/check_canvas_art.py
```

This compares visible previews and decoded PNGs, including the download
when Glitch is showing the original. It checks all four engines, PNG,
JPEG and WebP uploads, resize, preset and seed changes, failed decoding
and restoration. Both variants run on the same machine because Glitch
renders platform fonts. External requests are blocked and fail the test.

For interactive review, run
`python3 -m http.server --bind 127.0.0.1 --directory target/canvas-art 8000`
and open `/candidate/dither/` or `/candidate/glitch/` on that local server.

## Costs to review

The candidate loads three extra same-origin modules on each fresh page.
Luma currently crosses the byte boundary as a vector converted into a
typed array. Glitch copies a whole RGBA frame through checked per-pixel
writes. These operations increased repeated sample render times in local
Chromium testing. A future bulk transfer interface would need explicit
rules for byte lengths and whether the browser can retain the buffer.
