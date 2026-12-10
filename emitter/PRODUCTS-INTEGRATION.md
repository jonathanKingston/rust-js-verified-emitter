# Product-valued loop integration status

This is an uncommitted preparation port of original #53
`cf8211ef15aea43f9ef3a662331dcebd42aa6cd6` onto the root-owned private loop base
`0b4e7f1d0bcbcee432e3fc2d13f397b55567b902` (tree
`fa328d9957be1aaca044665f3a775ff369d8c6e0`). Original #53 history is retained.
Its old successful cohorts do not establish acceptance of this new tree.

## Implemented reconciliation

Internal monomorphic products use the existing immutable aggregate IR, with
structural identities distinct from nominal records. Constructors, projections,
pure `Std.uncurry`, captured continuations and record-valued loop results are
ported without Core/backend changes. Public signatures recursively containing
products still refuse before either output file is created. Unit product
components and existing unsupported type/effect/depth/layout cases still refuse.

Registered nominal identity is checked immediately after metadata stripping,
before primitive definitional equality or product normalization. The exact
existing monomorphic-Unit-alias condition and nominal interning are reused;
registered names cannot silently become primitive/product types. Handwritten
Lean/synthetic metadata regression pairs are prepared under
`tools/fixtures/product-alias-guard`; their compile/export checks remain unrun,
and no new refusal diagnostic is pinned before the actual trace.

Current nominal metadata, call signatures, original-source switch/preflight
checks, CoreScalarJs, compositional bytes, closed-call controls and captured loop
adapter refusal checks remain intact. No source snapshot replaces those files.
The existing scoped swap/unused-overflow/predicate mutation helpers remain.

The new wrong-decoder control changes one selected decoder definition. Its
positive control removes only that decoder's roundtrip/soundness laws and its
dependent source theorem, retaining unrelated source/step/callee/byte claims.
Restoring those three obligations must produce a strict checking rejection.
The public-product harness checks both output paths before spawning and after
refusal; stale JSON/certificate sentinels prevent the process from starting.
Full and byte-positive unit checks require the approved shared success guard and
a mandatory nonempty final `AeneasCallsArtifact.json_matches` axiom ledger on
stdout and no `sorryAx`, so a quiet exit0 interruption is not proof completion. Public-product refusal adds one
exact exporter reason to the existing catalogue;
resource failures, extra exceptions, signals and non-1 rejection exits remain
invalid. This does not broaden the kernel false-claim matcher.

## Validation performed here

Only lightweight tests have run (27 passed): scoped mutation/claim boundaries, false-success
and false-rejection controls, current captured adapter receipts, cohort identity
and nested snapshot normalization. The cohort generator contains **400 distinct
total rows**, retaining the prior 240-row prefix plus 160 aggregate rows. This is
a source/control inventory, not 400 executed Rust comparisons or new proof data.

## Required bounded acceptance

Before publication, root must schedule:

- Run the handwritten registered-U32/Bool/Prod alias refusals with actual raw
  traces and paired output absence, plus valid registered Unit/unregistered
  product positives; label these separately from Rust extraction.
- Fresh pinned Rust/Charon/Aeneas extraction; all 24 source declarations and
  callee links; exact interchange bytes and complete positive kernel certificate.
- Decoder roundtrip and soundness for arbitrary target values, commuting loop
  steps and the scoped wrong-tag byte-positive/full-negative control.
- Existing byte corruption, coherent swap, dropped-unused-overflow and
  conjunction-as-disjunction controls, with no resource/process failure accepted
  as semantic rejection; all retained adapter refusals must still pass.
- All 400 native Rust/Core/Oxc/legacy comparisons, snapshot isolation,
  signed-zero/noncoercion/panic checks, TypeScript and current browser documents.
  The 100,000/100,001 loop cases are stack-safety observations, not timings.
- Full unchanged verification, Rust checks and generated-proof/dist audits on
  the final combined tree, retaining every existing check and proof budget.

No Lean, Rust compilation, Studio proof job, browser run or benchmark was run for
this preparation stage. No commit or push is authorized yet. Runtime values and
public record APIs receive no new semantic contract. Source-to-functional-IR
certificates do not establish extraction, actual TypeFact/SSA/heap preservation,
native JavaScript arithmetic or Oxc/minifier correctness.
