# Browser-local Markdown renderer lab

Open the [local lab](http://127.0.0.1:8754/commonmark-lab/) after building.
Choose an example or paste text and switch backends. **Inspect limits** shows two
extra cases where the Rust renderer differs from both references. **Run spec locally** compares the
current pass and failure sets with [the recorded run](receipt.json).

## Reproduce

Use the root Rust nightly and wasm32-unknown-unknown target, Node 26.7.0,
CPython 3.12.6 (Unicode 15.0, with its stdlib LICENSE.txt), curl, shasum, Git and tar. Put these on PATH or set the indicated variable.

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
[pinned #328 compiler and VMs](https://github.com/jonathanKingston/rust-js-verified-emitter/tree/62c16beb92b83f68c9924c5bb05eff1d684e1c0a/experiments/shared-bytecode)
under target/commonmark. The emitted route builds llbc-emit-js from the current
checkout (base 09905f641209c2dae30dbc1c5085dda7802e3bd2). This leaves the default compiler and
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

## Same Rust, four browser routes

[engine/engine.rs](engine/engine.rs) and [renderer.rs](renderer.rs) implement
block and inline parsing, a delimiter stack, reference collection and lookup,
HTML blocks, entity decoding, link handling and HTML serialization. All
four routes call render with the input byte length and receive the output
byte length. The 8 MiB word arena holds input, normalized lines, nested
scratch, references, output and the same 55,496-byte dictionary. One byte
per word simplifies indexing in the current emitter. [The table generator](engine/entities.py)
packs HTML5 named entities, Unicode categories and case folds at build time.
Rust searches those tables at runtime. No spec inputs or answers are embedded.

- **Emitted JS** uses the repository's unmodified llbc-emit-js on Charon
  LLBC. [Bindings](engine/bindings.json) expose only word reads, writes and
  copying UTF-8 literals. The local [scalar shim](engine/scalar.mjs) supplies
  four checked-u32 ABI functions. [Transport](engine/io.mjs) loads the
  dictionary and moves UTF-8 in and out. This path has no Wasm or host
  Markdown logic. The local scalar shim carries no proof claim.
- **Direct Wasm** uses rustc, Binaryen and the same Rust source with
  [native storage and exports](engine/native.rs). No imported parser.
- **CM01 on JS and Wasm** uses one identical engine.bin from
  [a demo-only assembler](engine/assemble.py) over that same LLBC.
  [extend.py](engine/extend.py) adapts the two pinned #328 interpreter
  loops into the build directory. Stock #328 rejects this engine with
  `unsupported stream local`. CM01 is an incompatible experimental
  extension, with a magic header and little-endian entry address, unpacked
  register instructions, pooled constants, recursive calls saving registers
  16–255 and opcodes 27–31 for word load/store, literal copy, division and
  constant load. It bypasses the stock column encoding and loader. Limits
  include a 64 KiB program, 256 registers per frame and 256 frames. Only
  build-generated trusted programs are supported. The assembler handles
  this parser's restricted scalar and flat-record shapes and maps panic
  formatting to a trap. It is not a general Rust compiler.

[check.mjs](check.mjs) sends length-prefixed UTF-8 directly to a native
rustc executable and reads the complete HTML back. All four browser routes
matched native on **796 documents** including 652 official examples, eight
synthetic samples, two scope examples and 134 generated or boundary inputs.
The desktop test also runs both JS paths with WebAssembly disabled in their
worker. These finite checks provide no formal proof.

### Imported parser probe

After building, run `bash probe.sh` to reproduce the compiler diagnostics.
[The locked probe](pulldown/lib.rs) uses pulldown-cmark 0.13.6 with its HTML
writer. Charon extracts it. The default emitter rejects the byte-slice to
String wrapper with `only local structs are supported`. Even
`pub fn render(_: &[u8]) -> String { String::new() }` reproduces that
diagnostic. Enabling owned collections admits the reduction but rejects
the full wrapper's foreign `from_utf8` call. Supplying text directly still
hits `only local structs are supported` inside from_text. The scalar-unit
route rejects generic calls and stock #328 rejects a foreign ADT. A
byte-slice to constant u32 control passes all four probes. Pulldown is
absent from the browser and all measurements.

## Two distinct questions

**Spec coverage.** All six routes matched **652/652** unmodified
[CommonMark 0.31.2 examples](https://spec.commonmark.org/0.31.2/spec.json)
exactly, including raw HTML and whitespace. commonmark.js 0.31.2 uses
safe=false. cmark 0.31.1 is built from pinned C sources with WASI SDK 27
and configured for raw HTML. The page shows untrusted output as text only.
Do not insert these strings into a live page.

The Rust parser is experimental. The examples do not establish complete
CommonMark support. [Two extra probes](limits.json), with expected strings
from commonmark.js cross-checked against cmark, show real discrepancies.
Leading tab expansion changes tabs inside fenced code, and deep nesting
falls back to escaped text after 24 block or inline levels. Other untested
combinations of lazy continuations, HTML, autolinks and references may differ.

### Input boundaries

The four Rust routes preflight **32,768 raw UTF-8 bytes** in the transport
before copying input. Rust enforces **16,384 normalized UTF-8 bytes**. CRLF
and lone CR become a single LF. Each NUL becomes U+FFFD (three UTF-8 bytes).
A tab counts as one byte even if expanded into several indentation spaces.
An internal final newline also stays outside the count. Complex inputs may
exhaust bounded scratch or output space. The page stops workers after ten seconds.

The editor already supplies LF line endings. It counts UTF-8 bytes plus two
extra bytes per NUL for display and applies the same limits for every route.
It passes the original textarea value to the worker. [Browser tests](test.mjs)
also bypass the editor to exercise the four Rust workers directly.

| Input | Raw B | Normalized B | Worker outcome |
|---|---:|---:|---|
| 10,000 CRLF pairs | 20,000 | 10,000 | Empty HTML |
| 16,384 CRLF pairs | 32,768 | 16,384 | Empty HTML |
| 16,385 CRLF pairs | 32,770 | — | Preflight rejects with `RangeError: Input too large` |
| 5,461 NULs | 5,461 | 16,383 | Paragraph with 5,461 replacement characters |
| 5,462 NULs | 5,462 | 16,386 | Rust rejects the normalized length |
| 16,384 indentation tabs | 16,384 | 16,384 | Empty HTML |

The editor reports which size limit was exceeded. For the normalized
overflow case, Chromium worker diagnostics remain `Error: Rust panic` for
emitted JS, `RuntimeError: unreachable` for direct Wasm and
`Error: Rust panic or VM limit` for both CM01 interpreters. Those diagnostics
can also indicate unrelated failures, so the UI never translates a generic
panic or trap into a size error.

### Measurement scope

**Matched timings.** All six routes produced identical HTML for the eight
[original samples](cases.json), totaling 1,141 input and 1,727 output
bytes. Only this set is timed. Broader coverage and implementation limits
matter when interpreting transfer size. [The receipt](receipt.json) records
individual samples, file hashes, pass sets, environment and sizes.

| Same Rust | Cold raw / gzip9 / Brotli11 B | VM cached B in same order | First ms | Warm docs/s |
|---|---:|---:|---:|---:|
| Emitted JS | 126451 / 44808 / 34978 | same | 10.2 | 32653 |
| Direct Rust Wasm | 90644 / 42006 / 32942 | same | 7.0 | 123077 |
| CM01 + JS VM | 109686 / 52625 / 42709 | 107844 / 51667 / 41817 | 13.9 | 984 |
| CM01 + Wasm VM | 110663 / 53256 / 43298 | 107846 / 51668 / 41816 | 8.2 | 1752 |

| Reference | Cold raw / gzip9 / Brotli11 B | First ms | Warm docs/s |
|---|---:|---:|---:|
| commonmark.js | 152694 / 48109 / 39732 | 11.3 | 69565 |
| cmark Wasm | 126521 / 61467 / 50419 | 7.0 | 84211 |

Body sizes sum individually compressed minified responses, including worker,
glue, dictionary, program and runtime. All four Rust routes include the
same entities.bin (HTML entities and Unicode data) at **55,496 raw /
25,740 gzip 9 / 18,922 Brotli 11 bytes**. The VM-cached measurement caches
only generic VM files. It charges the dictionary again, along with the worker,
entry and program. A second worker checks the actual remaining gzip requests and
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
mdurl, repository, Unicode and CPython licenses. The Unicode data notice
comes from unicode-ident 1.0.12. The optional [pulldown probe](pulldown/Cargo.toml)
uses the [MIT-licensed crate](pulldown/LICENSE-pulldown-cmark). The demo and synthetic cases use the repository
license. The build uses [WASI libc](https://github.com/WebAssembly/wasi-libc)
from the SDK. Only source and the measurement receipt are tracked here.
