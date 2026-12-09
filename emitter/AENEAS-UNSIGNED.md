# Aeneas fixed-width unsigned stage

This patch implements **u8/u32** values, literals, casts and six comparisons for the
shared Aeneas frontend. It adds no Core/backend type or representation policy and
changes no production default. Existing u32 constructors and JSON encodings are
retained; byte values have a distinct `Value.byte` constructor and `byte_literal`
node. Cast nodes name only u8/u32 targets. Core validation reconstructs operand
widths and rejects mismatches. Calls, immutable records and pure `lift` values
use the existing certified functional path.

The actual extracted Rust fixture produces `UScalar.cast .U32 value` and
`UScalar.cast .U8 value`. Its record construction also produces
`let i ← lift (UScalar.cast .U32 value)`. Reification treats this specific pure
`Aeneas.Std.lift` as return; its definition is `Result.ok`, and the generated
source theorem must prove equivalence. No effectful Result or failure is erased.
Checked arithmetic stays u32-only. Byte arithmetic refuses even in unused or
unreachable functional branches; casts from/to signed, other-width or pointer
scalars refuse.

## Why usize remains refused

Pinned Aeneas `Aeneas/Std/Scalar/Core.lean` defines unsigned pointer width using
`System.Platform.numBits` (including `UScalarTy.Usize.numBits`). The Lean host
therefore cannot establish the target width of arbitrary Rust input, especially
when extracting Wasm32 on a 64-bit host. This patch does not invent that bridge.
The existing Aeneas Core-unit profile remains Bits64, but selected operations
here have fixed widths, so neither u8 nor u32 depends on that profile. A future
usize stage needs explicit original target provenance and a justified connection
to its functional scalar representation.

## Completed bounded checks

These results precede final dependency integration and the full merge gate:

- Three synthetic Rust interchange test groups passed on the Studio. They cover
  every byte literal, four fixed cast pairs against Rust casts, all six typed
  comparisons, invalid/mixed lanes and unsupported dead arithmetic. These are
  handbuilt functional JSON tests, not source certificates.
- Ten fresh Lean modules compiled with the pinned Lean 4.36.0 toolchain, including
  the model, compositional encoding, call/loop bridges, tactics and exporter.
  All ten new `AeneasUnsigned.lean` laws kernel-checked. Their axiom ledger uses
  standard propext/Classical.choice/Quot.sound where required; no custom axiom,
  sorry or native oracle was accepted.
- A fresh actual Rust/Charon/Aeneas host extraction produced 13 selected source
  bodies including a private callee. Every generated source-equivalence theorem
  and exact document-byte certificate checked. A mismatched literal byte input
  was rejected. A coherent u8-to-u32 cast forgery first passed its byte-only
  positive control, then failed the restored source proof. Three unsupported
  exports (byte addition, usize and signed cast) refused without output.
- That successful source cohort is **certificate-only: zero native/Core/Oxc
  comparisons and no browser/full-gate claim**. Its artifacts and report were
  retained under the Studio worktree's `target/browser-fixtures/aeneas-unsigned`,
  and copied locally to `/private/tmp/aeneas-unsigned-studio-evidence`.

The source certificate run used the existing untrusted exporter settings
(`-DwarningAsError=true --run RunAeneasScalar.lean`). Every certificate/model
kernel check retained `-j1 -M4096 -DElab.async=false -DwarningAsError=true`.
An initial attempt incorrectly imposed the kernel memory bound on the exporter
and failed resource checking; it counts as no evidence. A subsequent attempt
failed only a refusal diagnostic matcher, which was corrected before the complete
successful cohort. The untrusted exporter cohort's diagnostic maximum RSS was
about 5.51 GiB; Studio memory pressure stayed low and swap was zero. These are
resource diagnostics, not 1/2/4-worker benchmark measurements.

## Subsequent focused native/Core/Oxc cohort

With exactly two explicitly temporary files copied from the frozen LLBC unsigned
track (generic declarations and scalar diagnostic checker), the default source
harness subsequently passed **707 actual host Rust/Core/Oxc comparisons**,
TypeScript checks, primitive noncoercion, negative-zero and snapshot boundaries.
That fresh cohort reran all 13 source theorems, exact bytes, both negative controls
and three admission refusals, including the final process/resource guards. It is
separate from the earlier certificate-only cohort. A separate focused Chromium 158 run then passed all 707 observations and
the shared boundary checks against those same generated artifacts. No full-gate
result is claimed. Artifacts and a full-file hash manifest are retained locally in
`/private/tmp/aeneas-unsigned-studio-complete-evidence`; the earlier certificate-only
archive remains unchanged.

This Studio job overlapped an unmeasured proof-tooling warmup. Its elapsed/resource
diagnostics are not proof-worker performance evidence. Compiler/model settings
were unchanged; no shared Lean dependency was rebuilt or modified.

## Integration and current dependency

The patch is now rebased at `023f42ef0c6f69a8403348c56c32216a5693395b`
on the published LLBC unsigned parent `74eb8ab`. The generic declaration printer
and scalar diagnostic checker are supplied by that parent. The earlier Studio
cohort used exactly those two files as temporary copied dependencies; root checked
their bytes against the parent and removed the temporary copies before rebasing.
The historical dependency hash record remains at
`/private/tmp/aeneas-unsigned-temporary-dependencies.json`.

The ordinary build now separately kernel-checks `AeneasUnsigned.lean` after
`AeneasEncoding.lean` and runs the complete `aeneas_unsigned.mjs` driver after
the existing Aeneas record driver inside the same Lake environment. The authoritative
browser list retains its prior seventeen documents and adds the actual-source
`AENEAS UNSIGNED PASS` document, for eighteen total. `--certificates-only`
remains a diagnostic mode and is never used by the full gate.

On this integrated revision, fresh local source/model/TypeScript/Chromium checks
passed, followed by the **complete authoritative verification suite with all
eighteen Chromium documents** and full repository lint, run serially. This retains
the existing four Rust crate suites, all source/byte/negative/mutation/forgery
checks, actual loop/native/legacy controls, genuine LLBC host64/Wasm32 checks,
declarations, DOM and Todo checks; the new 707-observation source cohort also runs
inside the ordinary build. No check was skipped in the successful full rerun.

The first integrated attempt exposed a missing exhaustive `Value.byte` alternative
in the existing handwritten u32 loop-result codec proof. One explicit rejecting
case was added; `decodeU32` and its contract are unchanged. A separate bounded
kernel check passed, then the complete suite was rerun from the beginning. The
failed compile and its recovery output count as no accepted proof evidence.

All **22** rebuilt default distribution files match the previously verified byte
map exactly. All **five** generated proof files match verified LLBC parent
`74eb8ab`, with the exact file set unchanged and no extra proof outputs. The
semantic integration inputs are `tools/build.sh`, `tools/verify.py` and that one
codec-proof case. Local evidence is retained in
`/private/tmp/aeneas-unsigned-integrated-full-retry.log`,
`/private/tmp/aeneas-unsigned-integrated-lint.log` and
`/private/tmp/aeneas-unsigned-integrated-audit.json`; the failed first full attempt
remains separately in `/private/tmp/aeneas-unsigned-integrated-full.log`.

These are correctness checks, not performance measurements. Earlier separate
Studio cohorts remain recorded above; their timings are not pooled with this run
or any proof-worker benchmark. Hosted exact-head verification and publication
remain root integration steps.

## Proof limits

The new laws concern functional byte construction, codec injectivity/disjointness,
cast evaluation, mathematical widening, equality and arithmetic refusal. Generated
certificates check each actual extracted declaration and exact interchange bytes.
They do not establish Rust-to-Aeneas extraction, original target metadata, Rust
JSON/Core TypeFact preservation, operand/SSA correspondence, JavaScript Number
or signed-zero semantics, Oxc printing/parsing/minification, alias heaps or complete
Rust-to-JavaScript verification. Tests and these model lemmas are separate evidence.
