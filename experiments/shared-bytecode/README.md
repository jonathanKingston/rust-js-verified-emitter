# Shared bytecode experiment

Can a compact program plus a reusable interpreter beat handwritten JS on
delivery cost? The program alone was smaller. **The full application
cost more, even with two packages sharing one runtime.** Bundling improved
startup but made each package pay for the interpreter again.

## What runs

```text
Rust → Charon LLBC → typed stream control flow + validated scalar Core
                         ├── register allocation → packed bytecode → JS or Wasm VM
                         └── structured JS → direct module or two static exports
```

The [frontend](src/streams/mod.rs) uses the repository's LLBC reader.
The experimental [whole-function layer](src/streams/shared/mod.rs)
validates the call graph, operands and control flow around scalar kernels
from [core-ir](../../crates/core-ir). The [encoder](src/streams/encode.rs)
writes bytecode directly, without parsing emitted JS. Both
[interpreters](runtime/) consume the same bytes. The direct JS control
and the hybrid's static JS come from the same validated stream bodies.
The hybrid overrides only `unicode_sum` and `run_stats` at module load.
Its named `fallback` export retains every interpreted function. Panics
propagate without retry. No runtime JS source compilation is needed.

Use **trusted compiler output only**. This is a restricted prototype for
a borrowed byte slice, checked u32 arithmetic, bools, loops, acyclic
calls and fixed scalar records. It uses a 256-slot register file, 16-bit
instruction offsets and a synchronous Wasm instance. The public failure
is `Error("Rust panic")`. Tests check observable success or panic and
recovery, without distinguishing every panic cause. These are finite
differential tests. No formal proof covers this lowering or these VMs.

## Replay from the repository root

Use the repository's pinned Rust nightly (2026-11-25) with rustc-dev,
rust-src and the wasm32-unknown-unknown target. Put the following tools
on PATH. The observed run used macOS arm64.

- [Charon from the pinned Aeneas bundle](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.06-7d2dc39),
  0.1.336 at `e24d723784bbaf54f33165d3b50ef1fe056de168`
- [Binaryen wasm-opt 134](https://github.com/WebAssembly/binaryen/releases/tag/version_134.a)
  (version_134.a)
- Node 26.3.0 with native `Uint8Array.fromBase64` and `Response.bytes`.
  The root lockfile pins esbuild 0.25.12.

```sh
npm ci
bash experiments/shared-bytecode/replay.sh
```

This runs the Rust tests, extracts the four [fixture modules](fixtures/),
builds the native oracle, compiles the VMs and controls, then runs parity
and gzip accounting. Artifacts go to a fresh printed temporary directory.
All fixture code and synthetic inputs are included under the repository
license. No downloaded corpus, prior dist build or sibling study is needed.

For the optional browser pass, use a separate Playwright install.

```sh
tools=$(mktemp -d)
npm install --prefix "$tools" playwright@1.61.1
"$tools/node_modules/.bin/playwright" install chromium --only-shell
NODE_PATH="$tools/node_modules" bash experiments/shared-bytecode/replay.sh --browser
```

The [browser driver](browser/run.mjs) serves loopback HTTP only. It
writes report.json and samples.json alongside the temporary build.
It checks the server log against browser Resource Timing, and compares
the page summary, panic behavior and fallback with native Rust.

## Observed 21-export replay

41 Rust tests passed. The native oracle supplied 27,271 cases with
11,597 panics. The JS runner checked 381,794 outcomes including explicit
fallbacks. The program took 1,835 bytes raw and 1,323 bytes under ordinary
gzip level 9. The table includes loaders and entry modules.

| Delivery | Cold body B | Next package B | Cold result ms | Mixed µs |
|---|---:|---:|---:|---:|
| Handwritten JS | 1,781 | 1,781 | 97.7 | 3.69 |
| Direct generated JS | 2,175 | 2,175 | 93.7 | 6.67 |
| JS VM split | 2,982 | 1,422 | 149.7 | 82.15 |
| JS VM bundled | 3,196 | 3,196 | 100.4 | 83.70 |
| JS hybrid split | 3,698 | 2,138 | 149.4 | 13.69 |
| JS hybrid bundled | 3,834 | 3,834 | 92.6 | 13.88 |
| Wasm VM split | 3,606 | 1,424 | 170.6 | 54.17 |
| Wasm VM bundled | 4,014 | 4,014 | 92.9 | 54.32 |
| Wasm hybrid split | 4,322 | 2,140 | 167.4 | 11.81 |
| Wasm hybrid bundled | 4,666 | 4,666 | 95.4 | 11.69 |

Five rounds per variant, 150 navigations in Chromium 149.0.7827.55,
20 ms emulated latency and 10 Mbit/s. Each fresh context opens a list,
then detail with zero library transfer, then an export page under a
second package URL. Split VMs reuse runtime URLs. Single-response
modules embed base64 data and forfeit that reuse. Sizes exclude common
HTML and headers. Cold time is the median from navigation start to the
summary DOM write, before paint. Mixed measures eight warm calls on
the export page, with one warmup and five batches of 400 iterations.
Small timing differences are noisy. Bundling also changes decoding and
Wasm streaming, so this comparison cannot isolate network latency alone.

An earlier 61-export exploratory run used additional workloads outside
this bounded replay. Under ordinary gzip the JS and Wasm hybrids moved
from 148 and 173 ms cold to about 99 and 100 ms bundled, while two-package
transfer grew by 4,097 and 5,227 bytes. Those historical results are
context only. The commands above reproduce the 21-export experiment.
