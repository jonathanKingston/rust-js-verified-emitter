# Private LLBC flat-record storage

The existing opt-in `compile("llbc", source, manifest)` path now admits a narrow
private-storage slice. Legacy compiler admission/output and production defaults
are unchanged. This stage reuses the scalar lowerer, Core storage/effect model
and restricted Oxc backend; no separate frontend or handwritten JS template is
introduced.

## Source contract and lowering

Ordinary exported roots still resolve uniquely as local Normal definitions.
Reference-bearing reachable components additionally require the shared storage
plan: explicit safe Rust ABI, supported region identities and unit pointer
metadata, closed local calls and flat u32/bool record fields. Private inherent
methods must match their declared Self record. Region-only arguments are retained;
no lifetime equivalence is inferred from their numeric IDs.

Source logical local types remain distinct from runtime Core binding types. A
planned owned Record local gets one writable RecordRef at its initial aggregate.
Every later scalar field read/write uses that handle. Shared borrows weaken
access without copying/freezing storage; mutable reborrows keep identity. Calls
share the same store. Moved references and StorageDead invalidate source bindings,
without deleting the referenced store. Checked arithmetic executes before the
following write. Errors stop execution and preserve prior writes.

Private call results are scalar/Unit with direct local destinations. Public
references/ref results, scalar cells, whole-record moves/copies/replacement after
borrowing, nested storage, drops, nontrivial unwind cleanup and reference-bearing
branches/loops refuse. Two-phase reservation allows only direct scalar-local or
constant Use preparation and inert bookkeeping before its consuming call. Existing
pure scalar/immutable-record components retain their original path and checks.

A present trait_impls table is mandatory for new storage admission. Typed argument
classification rejects unknown/opaque types and potentially applicable bare Self
variables, selected-record implementations even without method declarations,
malformed metadata and generic local implementations conservatively. Existing
selected-record TraitImpl-method refusal also remains. This is an admission check
on the supplied extraction, not a proof that extraction metadata is complete or
that Rust destructor/borrow semantics have been verified.

## Recorded validation

The first focused completed cohort had 224 public native/Core/Oxc/legacy
observations and a separate 512 private native/Core state observations. After
metadata review and adding seeded cases, a fresh cohort passed **384 public
observations: 224 boundary and 160 deterministic seeded cases**, plus a separate
**512 private state observations**. These cohorts are not pooled.

Public tests cover shared/mutable calls, inherent methods, repeated reborrows,
immutable returned records, checked overflow and exact Rust panic shape. The
same Node assertions run in pinned Chromium158 against actual generated modules;
no timing measurements are taken. Signed zero, noncoercion, returned-value
isolation, exact exports and TypeScript declarations are checked separately.

The private test harness invokes the same reachable private source callee in
native Rust under catch_unwind and in Core execute_in_storage. It observes the
different state after write-before-overflow versus overflow-before-write. This
is explicitly **not public JavaScript heap-after-panic parity**: the admitted
public ABI cannot expose that private heap. A test-only Rust example supplies
private Core observations without adding a compiler/public reference ABI.

Four mutations of the fresh extraction require diagnostic exit1, no signal or
resource failure and no output module/declaration. Emitter tests additionally
exercise malformed traits/unknown Self, omitted methods, missing metadata,
readonly/dead/moved/initialization/refusal cases and unchanged pure output. The
archived #57 legacy local_call JavaScript remains byte-identical, including when
newly retained metadata is omitted. Fixture excerpts retain exact original
function/type/table entries and full-source hashes; hashes bind evidence rather
than prove extraction correctness.

## Proof boundary

`proof/LlbcRecordStorage.lean` adds three small general kernel-checked model laws:
expression translation, ordered program translation with **explicit callee
correspondence**, and checked failure skipping the following write. Existing
CoreRecordStorage.failure_retains_prior_write is reused, not counted as new work.
Final new axiom ledgers use only standard propext/Quot.sound, without custom
axioms, sorry or native oracle.

These grammars are mathematical models, not the actual LLBC or Rust Core ASTs.
Handle resolution is an explicit supplied mapping, not a verified implementation
of source place resolution. Allocation, actual decoder/planner/TypeFacts,
interpreter preservation, call substitution/borrow validity, source-to-Core byte
printing, JavaScript arithmetic/heap and Oxc remain separate open bridges. There
is no new complete LLBC source/byte preservation certificate for mutable effects.
Every existing pure/source/byte/forgery check remains required. Pure Aeneas
success-result certificates cannot establish mutable failure-state observations.
