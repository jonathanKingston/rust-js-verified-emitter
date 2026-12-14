# Browser-local Markdown renderer lab

Open the [local lab](http://127.0.0.1:8754/commonmark-lab/) after building.
Choose an example or paste text and switch backends. **Next mismatch** cycles
through the Rust renderer's differences. **Run spec locally** compares the
current pass and failure sets with [the recorded run](receipt.json).

## Reproduce

Use the root Rust nightly and wasm32-unknown-unknown target, Node 26.7.0,
Python 3, curl, shasum, Git and tar. Put these on PATH or set the indicated variable.

- [Charon from Aeneas nightly-2026.12.06-7d2dc39](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.06-7d2dc39)
  (0.1.336 at e24d723784bbaf54f33165d3b50ef1fe056de168)
- [Binaryen version_134.a](https://github.com/WebAssembly/binaryen/releases/tag/version_134.a)
- [WASI SDK 27](https://github.com/WebAssembly/wasi-sdk/releases/tag/wasi-sdk-27)
  with WASI_SDK_PATH set to the extracted SDK's absolute directory

From a checkout with origin pointing to this repository, run

```sh
cd browser/commonmark-lab
npm ci
bash build.sh
python3 -m http.server 8754 --bind 127.0.0.1 --directory ../../dist
```

The static output is in dist/commonmark-lab at the repository root. Serve
.mjs as JavaScript and .wasm as application/wasm. No CDN or backend is needed.
The build downloads the two hash-checked upstream inputs and archives the
[exact #328 compiler and VMs](https://github.com/jonathanKingston/rust-js-verified-emitter/tree/62c16beb92b83f68c9924c5bb05eff1d684e1c0a/experiments/shared-bytecode)
under target/commonmark. It leaves the working tree, default compiler and
shared demo index alone. Use trusted compiler output only.

In another shell from the same demo directory, run

```sh
node_modules/.bin/playwright install chromium --only-shell
node test.mjs
# To replace the recorded run on this machine
node benchmark.mjs
node test.mjs
```

The first test checks the checked-in hashes, sizes and pass sets. Toolchain
or compression differences may require regenerating the receipt. The last
test rechecks those values, drives the real page at 1280×900 and 375×812
with mobile emulation, tries inert markup, switches backends and compares
the full HTML strings. Screenshots go to target/commonmark.

## What runs

[renderer.rs](renderer.rs) consumes borrowed UTF-8 and yields flat block and
inline records. It handles headings, code fences and spans, quotes, list
markers, links and images, emphasis runs, breaks and escapes. #328 has no
owned string result or recursive calls. [writer.mjs](writer.mjs) is a
substantial part of all four Rust routes. It manages containers, delimiters,
reference resolution, entity decoding, URLs, raw HTML decisions and output.
There is no all-Rust HTML string export. Emitted JS uses the experimental
stream compiler's direct output. The production emitter is outside this
comparison. Both interpreters load identical md.bin bytes. Direct Wasm
uses rustc with [a small ABI](bridge.rs).

[check.mjs](check.mjs) records calls and compares every field with native
Rust. It drives the writer again with the native answers and checks the
operation sequence and HTML. All four browser routes matched this oracle
on 794 documents (9,371 native operations). These include 652 spec examples,
eight original synthetic samples and 134 boundary and generated inputs.
This tests finite agreement. It gives no formal proof or independent
validation of the shared host.

## Two distinct questions

**Spec coverage.** Exact strings, including whitespace, against the unmodified
[CommonMark 0.31.2 JSON](https://spec.commonmark.org/0.31.2/spec.json).
The partial renderer passed **634/652** on all four routes. The 18 misses
in receipt.json involve tabs, lazy quote continuation, multiline or escaped
references, nested links and images, and raw HTML. The page limits normalized
input to 16 KiB and terminates a worker after ten seconds. The host falls
back to escaped text at nesting depth 32.

Both [commonmark.js 0.31.2](https://www.npmjs.com/package/commonmark/v/0.31.2)
and [cmark 0.31.1](https://github.com/commonmark/cmark/tree/0.31.1) passed
**652/652**. The npm lockfile pins JS dependencies. cmark runs as a WASI
reactor compiled from upstream C with no filesystem or network. The HTML
writer's safe option is false and cmark uses CMARK_OPT_UNSAFE for spec
compatibility. All output is untrusted. Only textContent displays it.
There is no rendered preview or display filtering in the benchmark.

**Matched work.** Only [eight synthetic cases](cases.json) are timed.
Each batch must return all eight fixed HTML strings in order. Inputs total
1,141 UTF-8 bytes and outputs total 1,727 bytes per set. Coverage differences
prevent treating a smaller partial renderer as an equivalent replacement.
The receipt records individual samples, hashes, environment and file sizes.

| Same Rust + JS host | Cold raw / gzip9 / Brotli11 B | VM cached B in same order | First ms | Warm docs/s |
|---|---:|---:|---:|---:|
| Emitted JS | 105246 / 30129 / 24369 | same | 10.6 | 23188 |
| Direct Rust Wasm | 94915 / 29376 / 23823 | same | 10.9 | 25397 |
| Bytecode + JS VM | 96939 / 30750 / 25165 | 94206 / 29278 / 23799 | 12.1 | 10526 |
| Bytecode + Wasm VM | 98019 / 31385 / 25813 | 94208 / 29279 / 23806 | 12.8 | 13333 |

| Reference | Cold raw / gzip9 / Brotli11 B | First ms | Warm docs/s |
|---|---:|---:|---:|
| commonmark.js | 152694 / 48109 / 39732 | 12.7 | 61538 |
| cmark Wasm | 126521 / 61467 / 50419 | 7.9 | 76190 |

Body sizes sum individually compressed minified responses, including worker,
host, glue, program and runtime. Only generic VM files get a fresh cache
lifetime. A second worker checks the actual remaining gzip requests and
the first result. Raw and Brotli use the same file sets. No VM files apply
to the references. Common UI, source display, headers and test data are excluded.

Chromium 149.0.7827.55 on Apple M1 Max, five rotating rounds per route,
fresh contexts in one browser, loopback gzip9. First measures worker creation
through receipt of the first complete HTML for Field notes, before display.
Warm measures a single message with 20 copies of the set after one equivalent
warmup, including reply transfer. Output checks run outside the timer.
Short runs are noisy. Neither timing describes public network latency.

## Attribution

The CommonMark examples by John MacFarlane and contributors retain
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The
generated licenses.txt includes the upstream cmark, commonmark.js, entities,
mdurl and repository licenses. The demo and synthetic cases use the repository
license. The build uses [WASI libc](https://github.com/WebAssembly/wasi-libc)
from the SDK. Only source and the measurement receipt are tracked here.
