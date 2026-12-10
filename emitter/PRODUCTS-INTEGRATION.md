# Product-valued loop integration status

This is a private integration port of original #53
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
Lean/synthetic metadata regression pairs are under
`tools/fixtures/product-alias-guard`. Fresh validation captured three exact
registered-alias refusals and checked both positive controls before pinning the
new diagnostic; these are not Rust extraction observations.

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

## Bounded validation

The private checkpoint `9332d91723b85e1a8fd4bc6462dd3a25b42ff8b0` (tree
`798a980ac1dea55e95b7ea300641489002ee27cd`) passed a fresh, isolated local
validation. Pinned Rust → Charon → Aeneas extraction produced 24 definitions.
All **400 total** cases matched native Rust, Core, Oxc and the legacy emitter.
The cohort retains the prior 240-row prefix and adds 160 aggregate rows.
Snapshot identity/isolation, signed zero, public noncoercion, panic/overflow,
TypeScript and the 100,000/100,001 stack checks passed. These are not timings.

The whole positive certificate printed all 49 required ledgers: 24 callee,
24 source and exact JSON. The selected wrong-decoder byte control retained
exactly 48 ledgers; restoring its two codec laws and dependent source claim
produced a normal checking rejection. Original-byte corruption, coherent swap,
deleted unused overflow, public-product paired-absence refusal and captured
adapter refusals passed. An independent post-audit checked every positive
certificate's final completion, no `sorryAx`, and all actual process statuses.

Separate cohorts passed: 48 record cases, 29 nominal-empty/Unit cases, eight
handwritten predicate truth-table cases, and two positive/three refused
handwritten Lean/synthetic metadata alias pairs. Do not pool them with the 400
extracted loop cases. The alias negatives each returned normal exit1, empty
stdout, paired output absence and exactly the captured nominal Unit-alias
invariant diagnostic.

All 84 Lean invocations were retained: 36 runtime refusals, 12 kernel negatives,
13 completion-audited certificate positives, 16 model/source positives and seven
runtime positives. Every kernel check used `-j1 -M4096 -DElab.async=false
-DwarningAsError=true`; untrusted exporter budgets were unchanged. The three
reused compiler binaries were hash-bound to the validated base after all compiler
Rust sources/manifests/locks were proved byte-identical. Native fixtures and
Lean models were compiled freshly. No browser run or full gate was performed.

The evidence is retained outside Git at
`products-integration-53/validation-01` in the external build archive. Its
`FINAL.json` SHA-256 is
`2de47526ea051ce03b98d7205ac8a87374a1612818e57decc8be6a7160f52cca`.
Raw stdout/stderr and invocation receipts are retained; all eight whole-product
positive/forged inputs match archived exact bytes by recorded input SHA-256.
The frozen executed source is unchanged by later diagnostic-catalogue and
documentation updates.

## Durable CI wiring after the frozen run

`tools/product_alias_checks.mjs` is called by the existing loop export driver.
It explicitly checks the two positive dependency/claim inventories and all three
captured refusals, using the central mandatory success guard and exact observed
refusal catalogue. Every stale module/JSON/certificate blocks all processes;
raw module/kernel/refusal outputs and statuses are retained. A fixture-only
`fixture_ready : True` ledger makes even its module compilation completion
explicit. These additions passed a separate fresh durable-driver run at
`1a1590c9d1476ad96cd46f8af2dceb4f1ff1f415` (tree
`c72bbe0bf2dbf220ded3ae9dabb3863a2be8891a`): the axiom-free fixture-ready
ledger, both full positive certificates (three/five claims), and all three exact
refusals. All eight Lean invocations and both diagnostic streams were retained;
70 archived files were fully content-verified. This run is handwritten/synthetic
alias evidence, not another extracted 400-case cohort. The extracted Rust,
exporter, models and 400-case proof/runtime artifacts remain byte-identical to
9332d91. All 57 lightweight rejection/certificate/driver tests also passed.
The final combined full CI gate remains pending the foundation train.

## Foundation reconciliation and frozen-artifact replay

Private merge `3f48fdd1358f9c835737090d71fb005ca5951ad2` (tree
`7a13e257c40c568d14d1c15a3e99d3366cb20d92`) includes foundation parent
`89192083bb635d4172fe60016fe7267d519d4e4c`: exactly eight validation-tooling
files and six BigInt-AST/profile files relative to the loop base. All 55
protected model/reifier/fixture/control files stayed byte-identical. The build
keeps every existing test and adds the two product test files.

A separate replay used the same frozen 9332 JSON, LLBC, 400 rows and native
executable with the validated 27d compiler binaries. All 62 Rust/build inputs
and binary hashes matched their receipt. Native/Core/Oxc/legacy observations
matched; both JavaScript modules and both declarations were byte-identical to
9332. Syntax, TypeScript, signed-zero, snapshot, panic, noncoercion and stack
controls passed. This is no fresh Rust compilation, extraction or Lean proof
cohort. All 57 lightweight Node tests and 12 validation-tooling tests passed.
The replay archive's 44 file contents were verified; the compact JSON receipt
binds its hashes separately from the original kernel cohorts.

## Remaining integration

Before publication/adoption, run unchanged verification, Rust checks, browser
documents and generated-proof/dist audits on the final combined tree. Keep every
existing check and proof budget. Root owns that scheduling and publication; this
private checkpoint has not been pushed.

Public record APIs receive no new semantic contract. Source-to-functional-IR
certificates do not establish extraction, actual TypeFact/SSA/heap preservation,
native JavaScript arithmetic or Oxc/minifier correctness. The transitive public
product refusal follows record fields recursively and fails closed on depth
exhaustion; the direct product refusal was executed, while the transitive path
was source-audited.
