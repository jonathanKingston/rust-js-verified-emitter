# Opt-in Rust feature composition spike

The default emitter supports counted `while` loops, `if`, integer `match` and
direct calls separately. Does it also preserve the behavior when a loop
contains one of the other features? This is a small exploratory sample, not a
claim that every composition or these particular emitted bytes are certified.

Run from a checkout with the existing pinned Charon bundle, a built default
emitter from that checkout, and its generated scalar runtime. The regular
quickstart or `tools/compile_crate.sh` produces the latter two; this spike does
not rebuild or download them.

```sh
python3 tools/spike_feature_compositions.py \
  --charon /path/to/pinned/aeneas-bundle/charon \
  --emitter target/emitter/debug/llbc-emit-js \
  --scalar /path/to/generated/scalar.mjs \
  --out /tmp/vetch-composition-new
```

Use `--chrome /path/to/chrome-headless-shell` to run the same local check in
Chromium as well as Node. Output must be a new directory; logs and
`result.json` remain there. On a platform with a sandboxed command runner,
the Chromium check needs access to a localhost listener and a browser process.

- Four separate control programs run the constituent features.
- Three independent programs combine a counted loop with a branch, a match,
  or a helper call; fixed toy inputs exercise zero iterations and each arm.
- Native Rust must match handwritten expectations first. Then the exact
  emitted modules must agree with those native observations.
- A Rust program with a documented unsupported `usize` public parameter must
  get the named emitter refusal, not a setup/extraction or execution failure.
- A deliberate incorrect result in the Node comparison must be reported as
  wrong output, not an emitter refusal or runtime exception.

This script isn't wired into CI. It does not generate Lean certificates or
interpret a successful comparison as proof coverage.

## Observed on the initial spike

At `897244af`, with warm pinned tools and a prebuilt emitter on Apple Silicon,
all seven supported samples emitted and matched 35 native observations in Node
and Chromium. The documented unsupported control was refused and the deliberate
wrong result was caught. The seven emitted modules were byte-identical across
three fresh output directories.

The Node-only run took 3.7 seconds; two runs with Chromium took 4.9 and 5.2
seconds total. That excludes building/installing the toolchain and emitter.
For now, keep this opt-in. If we later want a gate, measure it inside an
existing job that already built the emitter rather than starting another runner.
