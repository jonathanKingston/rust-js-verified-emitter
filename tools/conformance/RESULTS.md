# Bounded storage probe results

One serial probe run on 2026-12-09 admitted all five roots in the legacy emitter
and matched **20 native Rust / Node ordinary-object observations** (four input
frontiers per root). The pinned Aeneas extraction also completed, generating
seven definitions. No Lean kernel/source certificate, shared-Core execution,
browser test, timing or broad gate was run for this probe.

Exact generated JavaScript, generated Lean, source/harness inputs, admission
records and Node output are in [`evidence/`](evidence/).
[`reproduction.json`](evidence/reproduction.json) records versions, compiler
binary and artifact hashes. [`llbc-provenance.json`](evidence/llbc-provenance.json)
contains the original seven selected declarations/signatures/bodies and the
Pair/Outer declarations; it is explicitly an excerpt, not complete compilable
LLBC. The exact full 270,373-byte extraction is archived as
[`reference_storage.llbc`](evidence/reference_storage.llbc), with its SHA256
recorded alongside the excerpt and generated outputs. Original command logs
remain at `/private/tmp/reference-storage-conformance/`; the complete extracted
input no longer depends on that temporary directory.
The archived input comments saying UNEXECUTED describe their preparation status;
this report records the subsequent actual execution.

## Admission and observed effects

The source inventory remains based on #54 (`4225bc3`). Emission used the verified
compiler binary from the separately maintained exporter-reuse checkout at
`a5680a26813ea3585d47927a60734980c14076f4`, hashed in the evidence. Each root was
emitted with its own `owned_collections: true`, `readable_locals: true`,
`export_only: [root]` configuration. All five emitted successfully. This is
legacy-path evidence, not new shared frontend admission.

| Root | Recorded native/legacy comparison coverage |
| --- | --- |
| `local_call` | Local mutable Pair passed to increment; returned incremented left, or panic at u32::MAX. |
| `write_then_check` | Caller-owned pair.right became 7 on success **and after overflow panic**; failing left stayed u32::MAX. |
| `observe_then_write` | Returned the prior shared read, then incremented caller-owned left; overflow retained original fields. |
| `nested_call` | Successful nested child mutation was visible through original outer.pair, saved recorded prior left; overflow occurred before saved changed. JS additionally retained child object identity. |
| `distinct_arguments` | Two distinct caller-owned records; first.left became 7 even when incrementing second.left panicked. |

Left frontiers were 0, 4, u32::MAX-1 and u32::MAX. Native Rust was compiled with
explicit overflow checks and unwind enabled. Mutated records remained outside
`catch_unwind(AssertUnwindSafe(...))`, so panic inspection observed their actual
storage rather than a returned/copyback substitute. The JS harness asserted the
exact `Error("Rust panic")` failure shape and compared post-call state.

The optional **LEGACY-JS-ONLY** observation supplied the same ordinary object to
both `distinct_arguments` parameters. Its actual output was:

```json
{"outcome":"ok","result":8,"pair":{"left":8,"right":19}}
```

No equivalent request was sent to native Rust. Two simultaneous Rust mutable
aliases would be invalid; this documents existing raw JS admission/identity
behavior, not Rust source conformance or a future alias policy. No getter/proxy,
reentrant host or nested-alias policy was tested.

## Actual Aeneas output and failure-state loss

The generated [`ReferenceStorage.lean`](evidence/ReferenceStorage.lean) contains
these exact definitions (comments omitted):

```lean
def increment (pair : Pair) : Result Pair := do
  let i ← pair.left + 1#u32
  ok { pair with left := i }

def write_then_check (pair : Pair) : Result Pair := do
  increment { pair with right := 7#u32 }
```

The original LLBC signature for `write_then_check` is `&mut Pair → ()` (function
ID 23; Pair type ID 6). Its LLBC body writes field 1 through dereference **before**
a two-phase mutable reborrow and call to `increment` (ID 20); unwind resumes.
The legacy output retains that order:

```js
pair.right = 7;
v3 = pair;
v2 = $f20(v3);
```

This is an exact excerpt from
[`write_then_check.mjs`](evidence/write_then_check.mjs), inside `$f23`.
On overflow, native/legacy caller storage retains right=7. Aeneas instead passes
an updated immutable value into `increment`; its function result is an effectful
`Result Pair`, with the Pair returned only on success.

The pinned `Aeneas/Std/Primitives.lean` defines Result as `ITree RustEffect α`;
its admitted `RustEffect.Input` is `fail : Error → ...`, its output is PEmpty,
and `Result.fail` is `Result.vis (.fail e) PEmpty.elim`. There is no mutable-heap
write event or updated Pair in that failure constructor. This was a source read,
not a new kernel proof or concrete evaluation of the extracted Lean.

Success-state representations in the same actual file are:

- `increment : Pair → Result Pair` and `write_then_check : Pair → Result Pair`:
  Unit source result is replaced by the returned updated mutable argument.
- `observe : Pair → Result U32`: shared input produces no changed state.
- `local_call : U32 → Result U32`: local borrow update is consumed internally.
- `observe_then_write : Pair → Result (U32 × Pair)`.
- `nested_call : Outer → Result (U32 × Outer)`.
- `distinct_arguments : Pair → Pair → Result (U32 × Pair × Pair)`.

No separately named backward functions appear in this generated file for these
simple nonescaping borrows. Updates are returned directly, with products for
source results plus multiple updated arguments. In particular the actual
`distinct_arguments` definition is:

```lean
def distinct_arguments
  (first : Pair) (second : Pair) : Result (Std.U32 × Pair × Pair) := do
  let i ← second.left + 1#u32
  ok (7#u32, { first with left := 7#u32 }, { second with left := i })
```

The original LLBC writes first.left before the potentially failing second
increment. The functional definition rebuilds first only in its successful
return value. A wrapper that copies back returned records at function exit
would lose the already observed write on failure.

Functional source equality alone therefore cannot establish the required public
heap/error observations. Future Aeneas storage lowering needs original
LLBC/signature/borrow provenance and a checked connection to ordered heap effects,
or an explicitly justified restriction/failure policy. These observations do
not prove that reconstruction is possible from the functional term alone, and
do not justify changing the legacy mutation or alias ABI.
