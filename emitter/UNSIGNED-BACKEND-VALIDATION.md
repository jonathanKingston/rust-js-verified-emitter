# Unsigned backend acceptance and dependency scope

This is backend-only support for existing Core U8/U32/explicitly profiled Usize
values and casts. It adds no shared Rust-source admission, additional integer
type, arithmetic policy, product feature or exporter-reuse implementation.
The original unique #58 port is retained at `ba6bdfa452bf07339e96bf701ce0d73c9fe5e5d6`;
its source tree is `43e1026627c11118c08c47c2faa9e656b36647de`. The current train merges exact reviewed
proof #82 head `3c8b68c4c1f8486faea1ed1564f5486c9e3c7f62` as a dependency.

## Bounded evidence, kept separate

- **Rust/Node:** 151 executions including doctests (tooling 36, Core 30, backend 23,
  emitter 62), plus strict all-target Clippy for the changed tooling/backend
  crates. Six unsigned groups cover both explicit pointer profiles, all casts
  and comparisons, boundaries plus seeded full-width values, bad public inputs,
  Number -0, normalization, bounds/modulo before conversion, dead unsupported
  arithmetic, calls, simultaneous cyclic transfers and immutable records.
  Both generated diagnostic modules passed the actual shared Node adapter with
  its required completion sentinel. These are handbuilt-Core behavioral checks;
  the host's explicit u32 oracle is not a genuine native32 source extraction.
- **Small models:** all twelve CoreUnsignedValues laws were kernel checked by
  the separate foundation-model run. Current CoreUnsignedValues source SHA256
  is `57d99466d9325e69aaf459a722977f850f7bf0dc138123f54577da664ba5704e`, identical to that accepted run;
  its CoreScalar dependency source also matches. This Nat model excludes signed
  zero and does not prove native JS conversion or effect ordering. The
  bounds-before-small-conversion lemma assumes the admitted full-width bound.
- **Unchanged outputs:** eight same-input profiles matched accepted foundation
  binaries byte-for-byte for JavaScript and declarations. This compares the
  same retained inputs, not a new source extraction or performance cohort.
- **Unsigned browser:** one separate handbuilt-Core document passed on
  `Google Chrome for Testing 158.0.8127.107` with two hash-bound profile modules, a fresh
  browser profile, normal process0/no signal and exact active DOM
  `CORE UNSIGNED PASS`. Browser executable SHA256 is
  `463ae801b1c28c6b53631ba154a6347df021cdf332934b22c290db4a14453426`. The storage/array documents in the same
  receipt belong to a different component and are not counted here.

The Rust run used an isolated external target, two jobs, no incremental
compilation and reduced debug symbols; optimization, debug assertions and
arithmetic overflow settings were unchanged. Observed free memory stayed at 78%.
No benchmark or browser timing is claimed.

## Reconciliation with proof #82

All 65 accepted compiler crate/source/manifests/lock input hashes remain exactly
unchanged from the Rust/Node acceptance. The two changed tools/*.rs files are
#82's independently reviewed extraction/native source fixtures, not compiler
build inputs or extra #58 acceptance rows. No #61 files are included. Combined
light reconciliation passed 65 Node tests and 15 tooling tests plus syntax checks;
all old guards, loop models, CoreScalarJs and nominal checks remain present.

Local retained audit paths (not public CI artifacts):

- `/private/tmp/backend58-current-acceptance-01/{report,summary}.json`
- `/private/tmp/core-foundations-models-01/report.json`
- `/private/tmp/private-backend-browser-01/report.json`
- `/private/tmp/backend58-plus82-reconciliation/report.json`

Actual validator/TypeFact preservation, formatter/native JS representations and
arithmetic/conversion, and Oxc printing remain open bridges. These tests and
model laws do not establish complete Rust-to-JavaScript preservation. Adoption
still requires #82 (and its #80/#81 dependencies), actual combined-main/tree
validation and the complete Linux model/source/byte/negative/native/TypeScript/
browser/reproduction gate. No pending full-gate success is claimed here.
