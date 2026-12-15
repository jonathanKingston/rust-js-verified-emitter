# Sequencer controls

This example moves tempo, swing and phase conversion into a Rust crate compiled
by Vetch. It preserves the clock's three integer arguments. At 120 BPM with
25% swing, the two sixteenth notes last 156,250 and 93,750 microseconds.
The pair still lasts a quarter of a second.

The UI supplies whole-number BPM from 60 through 180, whole-number swing
percentages from 0 through 35, and a boolean offbeat flag. Round the base
interval first, then round the swing adjustment from that integer. For positive
denominators, adding half the denominator before unsigned division implements
the original nearest-integer rounding, including half steps.

## Run

Use the [pinned tool setup](../../README.md#compile-your-own-crate) and Node 20
or later. From the repository root, install the locked esbuild dependency and
run the native and generated checks.

```sh
npm ci
cargo test --locked --manifest-path examples/sequencer-controls/Cargo.toml
node examples/sequencer-controls/check.mjs ../aeneas-bundle
```

The checker invokes the ordinary [crate compiler](../../tools/compile_crate.sh)
in a fresh temporary directory. It compares all 8,712 input combinations to
the original floating-point calculation on both raw and minified JS. It also
tests invalid arguments, arithmetic failures and changed file contents.

## Check a staged clock directory

```sh
node examples/sequencer-controls/check.mjs ../aeneas-bundle --emit out-clock
node examples/sequencer-controls/check.mjs ../aeneas-bundle --check out-clock
```

`--emit` requires a new directory. It writes minified `controls.mjs` and its
unmodified Lean-generated sibling `scalar.mjs`. Keep them together. Each run
prints their SHA-256 digests. `--check` rebuilds both and requires byte equality
with those two regular files in the supplied directory. It never imports the
staged files. Missing files, symlinks and even one changed byte fail the check.

A clock host can call `timing(bpm, swing, offbeat)`, pass the returned
`base`, `delta` and `phase` to its chosen clock, then call `seconds(micros)`
on the result. The checker covers only these controls and their scalar runtime.
Other modules in the directory, including the loader and each clock backend,
need separate validation. The browser adapter, scheduling, synthesis, UI and
storage remain outside this example. No browser assets or deployment settings
change. These are differential tests and build checks, with no new Lean proof.
