# Checked private LLBC local arrays

The opt-in shared LLBC compiler admits straight-line local literal-aggregate
arrays of u8/u32/usize and narrow standard checked reads. Public boundaries retain
scalar/immutable record policy; no array, reference or slice ABI is introduced.
Production defaults and the legacy compiler remain unchanged.

## Integration contract

The same shared decoder retains array length/metadata, TypeVar identities and
presence of trait_impls. Each reachable function receives a checked array plan
before dependency discovery. Only a completely validated standard array Index
call is replaced by Core ArrayGet; unrelated calls keep existing admission.
Validation checks target-sized literal length, aggregate count/element types,
standard trait identities/implementation links/substitutions/signatures, immutable
borrow metadata, call cleanup and immediate scalar dereference. Missing/unknown
metadata and duplicate selected identities refuse. Selected callers require an
explicit safe, nonvariadic Rust ABI.

Ephemeral source array/read reference slots stay in a separate lowering state;
they are never general Core references or RecordRefs. A source aggregate creates
a Core array, a borrow captures its current value, and ArrayGet executes at the
source call even if the scalar result is unused. Its immediate dereference uses
the checked scalar SSA value. Storage markers invalidate the corresponding
source state. Real initializedness comes from actual Env reads, never preflight.

Original structure scanning and rvalue preflight skip only statements owned and
validated by the plan. Unsupported unused/dead original operations still refuse.
Mixed array plus record-storage functions or reachable closures refuse explicitly;
independent pure/storage behavior retains its existing path. No Core/backend
semantics are redefined. Whole-array moves/copies, mutation, repeat syntax,
nonliteral lengths, escaping loans, general scalar cells, slices and array-bearing
control flow remain later stages.

## Completed focused evidence

The final fresh run has separate target cohorts:

| Target/control | Positive source/Core/JavaScript cases | Fresh CLI refusals |
| --- | ---: | ---: |
| host64 / native Rust | 160 | 20 |
| genuinely extracted wasm32 / Rust Wasm | 90 | 20 |

Each refusal requires exit1, no signal/process/resource/internal failure and no
module or declaration output. Mutation inputs, diagnostics, status and command
receipts are retained. These are mutations of actual extraction bytes, not
additional Rust-source cases. The targets and cohorts are not pooled. Native
host32 behavior is not claimed.

The fixture uses explicit target-selected usize literals. usize::MAX initially
produced an unsupported global Read and was deliberately kept refused rather
than widening admission. An earlier native-driver brace error was corrected;
failed attempts and the earlier positive-only160/90 receipt remain separate.
The final harness uses unique run directories, records source/LLBC/module hashes,
and publishes browser modules only after both cohorts and all refusals succeed.
Hashes bind tested artifacts; they do not prove extraction correctness.

All75 emitter test executions and strict all-target clippy passed. These include
12 structural-schema groups and integrated tests for preserved panic points,
actual initialization and original dead-code refusal. Retained schema derivatives
are labelled separately from fresh source evidence. Actual generated host64/32
TypeScript declarations and focused pinned Chromium158 correctness passed.
Assertions cover full-width bounds before BigInt conversion, canonical elements,
signed zero, noncoercion, empty/unused reads and declared export surfaces. No
browser timing or performance benchmark was run. Full22-document merge validation
is still pending at this stage.

## Proof and maintenance boundary

Existing CoreArrays bounds/failure laws and the checked-index Oxc foundation are
reused. This stage adds no new Lean theorem or complete source/byte certificate.
Actual serde/trait/builtin identity validation, source borrow erasure, TypeFacts,
interpreter correspondence, Rust/Charon preservation, native JavaScript arithmetic
and Oxc printing remain open bridges. Behavioral comparisons and small existing
model laws do not close those proofs. Every existing source/byte/forgery check
remains in the authoritative gate.
