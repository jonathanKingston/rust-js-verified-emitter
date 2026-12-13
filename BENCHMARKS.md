# Default emitter vs shared backend: size and speed

The repository has two compilers from Charon LLBC to JavaScript: the default
emitter (`llbc-emit-js`), which builds the shipped demos, and the shared
Core IR → Oxc backend (`scalar-unit-emit llbc`). This page compares what each
produces for the same Rust sources: TodoMVC, the counter and the Markdown
scanner.

**Summary.** Both backends' TodoMVC and counter builds pass the same browser tests,
and you can ship the shared build today with `JS_BACKEND=shared`. Its default
profile is still clearly behind. TodoMVC is 1.5× larger after minifying and gzip,
and 1.3–1.9× slower on interactive steps. The scanner is about 27× slower.
The opt-in `compact-control` profile closes most of the speed gap: the scanner
matches the default emitter, and TodoMVC is within about 20% except at startup.
TodoMVC is still 1.45× larger after minifying and gzip. The production
default stays on the default emitter until the size gap closes. See
[ROADMAP.md](ROADMAP.md).

## Results

Measured on 13 December 2026 at `0b0680e` with the pinned Chrome for Testing
131.0.6778.85, headless, on a 4-core 2.1 GHz Xeon VM. Each value is the median of
15 rounds, after one warm-up round. The variants alternate, and each round
runs in a fresh tab. Compare the ratios, not the absolute times, which change
with the machine.

- **default**: the default emitter's `dist/` modules.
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

## Where the shared output loses

- **Scanner speed.** The default profile lowers the byte loop to a state
  machine. Each transition allocates an array of the live values
  (`$s15_incoming = [...]`), so the scanner allocates for every byte. The
  compact-control profile recovers structured loops, and with them the
  default emitter's speed.
- **TodoMVC size.** `todo-dom.mjs` is 349 KB raw in the default profile and
  246 KB in compact, against 75 KB from the default emitter. The default
  profile has 320 block functions, one per basic block, and compact forwarding
  removes 115 of them. Its helpers are not shared: 15 copies of the checked
  `u32` add, 16 record copy/object helpers and 13 host result decoders.
  It also has 552 empty `else {}` arms. Minifying removes the formatting,
  but the repeated checks still compress worse.
- **Interactive TodoMVC steps.** Re-validating host results and copying
  records at each call shows up in add, toggle and reload. Compact control
  removes most of the cost by forwarding single-use blocks.

## Shipping the shared build

```sh
JS_BACKEND=shared bash tools/build.sh ../aeneas-bundle
```

This runs the same build and checks as the default. At the end it puts the
shared backend's `todo-dom.mjs`, `todo-dom.d.mts`, `todo-app.mjs`,
`counter.mjs` and `counter.d.mts` in `dist/`, and the default emitter's
copies in `dist/default/`. The rest of `dist/` is unchanged: runtime, DOM
bindings, scanner and the other counter variants. `browser/todo/` and
`browser/index.html` then serve the shared modules. `tools/verify.py` checks
the default build: the default emitter's output stays the differential
oracle, and CI already runs the shared modules through these checks:

- `browser/todo/test.html` and the revised app's `abi/test.html`, which
  compares the shared and default modules call by call.
- The counter page (`tools/verify_shared_counter.py`) and the Lean
  translation validation of `counter-shared-llbc.mjs`.

## Reproduce

`tools/verify.py` runs the default-vs-shared comparison after the browser
checks, with 7 rounds. It writes `target/bench/report.{json,md}`, which CI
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
