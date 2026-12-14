# Default emitter vs shared backend: size and speed

The repository has two compilers from Charon LLBC to JavaScript: the default
emitter (`llbc-emit-js`), the historical baseline, and the shared
Core IR → Oxc backend (`scalar-unit-emit llbc`). This page compares what each
produces for the same Rust sources: TodoMVC, the counter and the Markdown
scanner.

**Summary.** Both backends' TodoMVC and counter builds pass the same browser tests,
and you can ship the shared build today with `JS_BACKEND=shared`. Its default
profile is still clearly behind. TodoMVC is 1.5× larger after minifying and gzip,
and 1.3–1.9× slower on interactive steps. The scanner is about 27× slower.
The opt-in `compact-control` profile closes most of the speed gap: the scanner
matches the default emitter, and TodoMVC is within about 20% except at startup.
TodoMVC is still 1.45× larger after minifying and gzip. The no-flag build uses the shared counter and keeps TodoMVC and the scanner
on the legacy emitter. See
[ROADMAP.md](ROADMAP.md).

## Results

Measured on 13 December 2026 at `0b0680e` with the pinned Chrome for Testing
131.0.6778.85, headless, on a 4-core 2.1 GHz Xeon VM. Each value is the median of
15 rounds, after one warm-up round. The variants alternate, and each round
runs in a fresh tab. Compare the ratios, not the absolute times, which change
with the machine.

- **default**: the legacy modules built with `JS_BACKEND=default`.
- **shared**: the shared backend's default profile. It is what CI builds,
  checks and replays in the browser: the revised two-root TodoMVC from
  `tools/verify_revised_app.mjs`, `dist/counter-shared-llbc.mjs` and the
  checked scanner `scanner-unit-llbc.mjs`.
- **compact**: the same sources and roots, built by `scalar-unit-emit` with
  `--features backend-js/compact-control` ([COMPACT-CONTROL.md](crates/backend-js/COMPACT-CONTROL.md)).
  Its TodoMVC passed `browser/todo/test.html` and the ABI differential
  `abi/test.html` locally. CI does not run those checks for this profile yet.

### Bytes

Each module is bundled with its runtime imports (esbuild, ESM, ES2024).
"min" adds `--minify`. Gzip is level 9. `todo-app.mjs` includes the
`js-dom` runtime and Web IDL dispatch, which are identical in all three builds.

| Module | Measure | default | shared | compact |
|---|---|---:|---:|---:|
| TodoMVC `todo-app.mjs` | raw | 103,143 | 419,236 | 307,020 |
| | gzip | 19,739 | 54,652 | 44,171 |
| | minified | 42,117 | 99,082 | 83,478 |
| | minified + gzip | **12,544** | **18,884** (1.51×) | **18,147** (1.45×) |
| Counter `counter.mjs` | raw | 1,417 | 3,956 | 3,005 |
| | minified + gzip | 388 | 397 | 339 |
| Scanner `scanner.mjs` | raw | 1,156 | 19,842 | 1,696 |
| | minified + gzip | 355 | 758 | 437 |

### Chromium timings

The TodoMVC steps drive the unchanged `browser/todo/index.html` through
the DOM, as a user would. Each timed step includes the style and layout it
causes. The page starts with 100 todos and empty storage.

| Step (ms, median of 15) | default | shared | compact |
|---|---:|---:|---:|
| Load and mount, empty storage | 25.8 | 30.2 (1.17×) | 28.5 (1.10×) |
| Add 100 todos (form submit) | 84.6 | 162.8 (1.92×) | 100.2 (1.18×) |
| Toggle each of 100 | 99.4 | 146.5 (1.47×) | 95.7 (0.96×) |
| 30 filter route changes (hashchange) | 97.3 | 112.4 (1.16×) | 108.5 (1.12×) |
| Toggle all, twice | 3.7 | 4.5 | 3.6 |
| Load and render 100 saved todos | 29.8 | 42.5 (1.43×) | 38.8 (1.30×) |
| Clear 100 completed | 1.8 | 1.6 | 1.9 |
| **Scanner throughput** (MiB/s, 1 MiB in 64 KiB chunks) | **321** | **12** (0.04×) | **320** (1.00×) |

## Why the shared output is bigger and slower

These figures come from the same local build. They use per-function esbuild
minification of `todo-dom.mjs` and Chromium CPU profiles of the TodoMVC
benchmark (5 runs of 200 todos after a warm-up, sampled every 50 µs).

### 1. Loops become state machines with packed live values (speed)

The default profile lowers every loop through cyclic Core dispatch:
`while (true)`, then a chain of `if (state === k)` tests (277 in TodoMVC,
in descending order, with no `switch`). Each transition copies every live
value into a new array and unpacks it in the next state (1,729 `x =
incoming[i]` lines):

```js
$s2440_incoming = [$s2442_argument, $s2443_argument, /* … 9 values */];
$s2439_state = 17;
continue;
```

The scanner takes several transitions per input byte, so it allocates several
arrays per byte. That accounts for nearly all of the 27× slowdown:
compact-control turns the loop back into `while`, and the scanner then
runs at the default emitter's speed (320 vs 321 MiB/s). In the
TodoMVC profile, garbage collection takes 382 ms in the shared build against
150 ms in the default and 163 ms in compact.

Compact-control fixes only part of this in TodoMVC. Nested loops, such as
`json::encode_number`, stay state machines. The live values move into `let`
slots instead of arrays, but the build keeps forwarding-only states
(`state = 17; continue;`) and stores that nothing reads. `encode_number`
minifies to 363 bytes from the default emitter, 2,724 from the shared
default (7.5×) and 1,202 from compact (3.3×). In the profile, the shared build
spends 2.7 s of 7.9 s in generated kernels and blocks. The default emitter
spends 0.7 s in its generated functions, plus 1.3 s in its `split`/`join`
replace helper. Compact spends 1.2 s.

### 2. Helpers are copied, not shared (size)

Each compiled root and host call site gets its own copy of the helpers it
uses. Before minifying, identical function bodies make up 28.7 KB of the
shared module's 96.8 KB (per-function minified):

| Helper | Copies | Distinct |
|---|---:|---:|
| `onEvent` (callback trampoline) | 7 | 1 |
| `checkedResult` (host `Result` decoder) | 13 | 4 |
| `checkedAddU32` | 15 | 1 |
| `recordCopy` / `recordObject` | 16 / 16 | 5 / 10 |
| identical `block` / `kernel` bodies | 320 / 96 | 223 / 73 |

Deduplicating them shrinks the minified `todo-dom.mjs` from 82.4 KB to
60.3 KB, but gzip only from 13.3 KB to 12.3 KB, because gzip already
compresses repeats well. Sharing helpers mostly helps parse time and raw size.
It is not what closes the transfer-size gap.

### 3. The per-function code is larger (gzip size)

After deduplication, the remaining gzip gap (12.3 KB vs 7.4 KB for
`todo-dom.mjs`) comes from how each function is written:

- **Basic blocks become functions.** There are 320 `block` functions (205
  in compact), each called with its live values. The default emitter writes
  structured `if`/`while` code with labelled `break`/`continue`.
- **Single static assignment copies remain.** 399 `const a = b;` copies in the
  shared build and 594 in compact. Minifiers do not remove them.
- **Results and options use tuples.** Branches pass `[true, value]` and
  `[false, error]` arrays. Every host `Result` is checked again with
  `checkedResult`: object shape, own-key count, tag, and `isWellFormed()` on
  strings, which is O(length). It is then repacked into a tuple, although
  `dom-checked.mjs` already enforces the same contract. The default emitter
  only tests `Object.hasOwn(result, "ok")` on the guarded value.

### 4. Shared by both backends: the demo's own JSON save

The largest single cost in the TodoMVC timings comes from the Rust demo, not
from either backend. `save()` re-encodes the whole snapshot after every
change. `json::encode_text` makes 34 full-string `replace` passes per title,
and `encode_number` builds digits by repeated subtraction. With 200 todos,
the default emitter spends 23% of all profiled time in its `replace` helper.
This makes add and toggle O(n²) in both builds. It inflates the absolute
numbers, but not the comparison.

### What would close the gap

1. Lower nested loops to structured `while` with `let` locals in compact-control,
   as it already does for the scanner, and drop forwarding-only states and
   stores nothing reads. This addresses most of the remaining speed gap and
   much of the size gap.
2. Emit each helper once per module and key it by its type: decoders, checked
   arithmetic, record copiers and the event trampoline.
3. Trust the `dom-checked.mjs` guard for host results and branch on the
   object directly instead of repacking it into a tuple. This removes the
   per-call re-validation and allocation.
4. Propagate single-assignment copies, and inline blocks with one predecessor.
   Compact forwarding already does part of this.
5. Separately, make the demo's JSON encoder single-pass. That would speed up
   both builds.

## Shipping the shared build

```sh
JS_BACKEND=shared bash tools/build.sh ../aeneas-bundle
```

This runs the same build and checks as the default. At the end it puts the
shared backend's `todo-dom.mjs`, `todo-dom.d.mts`, `todo-app.mjs`,
`counter.mjs` and `counter.d.mts` in `dist/`, and the default emitter's
copies in `dist/default/`. The rest of `dist/` is unchanged: runtime, DOM
bindings, scanner and the other counter variants. `browser/todo/` and
`browser/index.html` then serve the shared modules. For the shared counter alone,
leave `JS_BACKEND` unset or use `JS_BACKEND=counter`. To roll back either selection, rebuild with
`JS_BACKEND=default bash tools/build.sh ../aeneas-bundle`.

`tools/verify.py` passes the selected backend through to the build. Its
consumer checks use the installed files. CI also checks the shared modules through

- `browser/todo/test.html` and the revised app's `abi/test.html`, which
  compares the shared and default modules call by call.
- The counter page (`tools/verify_shared_counter.py`) and the Lean
  translation validation of `counter-shared-llbc.mjs`.

## Reproduce

To reproduce the legacy installation explicitly, prefix the
[verification command](README.md) with `JS_BACKEND=default`. Omit the
variable to exercise the no-flag build independently.

`tools/verify.py` runs a seven-round comparison after the browser checks.
The historical `default` row always uses the `JS_BACKEND=default` files
saved before installation, checked against the installed files or their
retained originals. The `shared` row combines the revised TodoMVC module,
the shared counter and the stock shared scanner. All installation modes keep
the legacy scanner. The separately certified compact scanner is outside this row.
It writes `target/bench/report.{json,md}`, which CI
uploads with the other receipts and adds to the job summary. The comparison
has no pass/fail thresholds. To run it yourself, put the modules in one
folder per variant. Each folder needs `todo-app.mjs` and `scanner.mjs`, plus
the modules they import, and optionally `counter.mjs`. Then run:

```sh
node tools/bench/run.mjs --chrome "$CHROME" --rounds 15 \
  --variant default=path/to/default --variant shared=path/to/shared \
  [--variant compact=path/to/compact] --json report.json --markdown report.md
```

To build the compact variant, build the emitter with
`cargo build --manifest-path emitter/Cargo.toml --features backend-js/compact-control --target-dir target/compact`.
Then rerun `tools/verify_revised_app.mjs` with that `scalar-unit-emit`, and
emit `scanner-scalar-unit.json` and `shared-llbc-counter.json` with it.
