# Shared-backend conformance inventory

This is a source audit at `4225bc34151a7ab709c681edd4acebdd200a8673`
(BigInt AST literals #54, including products #53). It describes admission at this
revision, not a complete Rust language implementation. The initial inventory
used source reads only. A subsequently authorized bounded probe admitted all five new legacy storage roots and matched 20 native/Node
observations, then freshly extracted Aeneas; see
[`tools/conformance/RESULTS.md`](../tools/conformance/RESULTS.md). No Lean proof,
shared frontend/Core execution, browser or broad gate was run for these probes.
The separate scalar-cell probe remains **UNEXECUTED**. Other evidence below names
existing checks rather than reporting fresh passes.

`SHARED-UNITS.md` records stages chronologically; its earlier refusal statements
can be superseded by later sections. The implementation is authoritative.
Follow-up scalar/backend work is deliberately outside this pinned inventory.
The production emitter remains a separate default path.

## Paths and status vocabulary

- **Core**: typed IR, validator and reference interpreter in
  [`crates/core-ir/src/lib.rs`](../crates/core-ir/src/lib.rs),
  [`records.rs`](../crates/core-ir/src/records.rs), and
  [`unit.rs`](../crates/core-ir/src/unit.rs).
- **JS**: restricted AST/Oxc lowering in
  [`crates/backend-js/src/lib.rs`](../crates/backend-js/src/lib.rs).
  Being expressible in Core is not sufficient for JS admission.
- **LLBC**: [`llbc_unit.rs`](src/llbc_unit.rs),
  [`scalar_core.rs`](src/scalar_core.rs), and
  [`scalar_core/cfg.rs`](src/scalar_core/cfg.rs).
- **Aeneas**: [`ExportAeneasScalar.lean`](../proof/ExportAeneasScalar.lean)
  reifies elaborated functional declarations; [`aeneas_core.rs`](src/aeneas_core.rs)
  decodes the closed interchange and lowers it to the same Core.
- **Legacy**: [`emitter.rs`](src/emitter.rs), [`owned.rs`](src/owned.rs),
  [`byte_loop.rs`](src/byte_loop.rs) and related modules. This path emits source
  directly and is not an implementation of the shared Core contract.

**Implemented** below means admitted by the inspected code, within its limits.
**Prepared** means a supporting layer exists but source admission does not.
**Gap** means absent or explicitly refused. A test containing synthetic Core or
JSON proves no claim about extraction. A source certificate proves no claim
about the Core adapter, Oxc printer, or native JavaScript semantics.

## Current feature map

| Feature | Core / shared JS | Shared LLBC | Aeneas exporter / interchange | Legacy and evidence |
| --- | --- | --- | --- | --- |
| `u32`, Boolean, Unit | Implemented; Unit private, public arguments restricted to u32/Boolean | Implemented | Implemented; actual Unit values/effects retained | Primitive public inputs u32/Boolean; Unit results. `tools/scalar_conformance.rs`, `scalar_conformance.mjs`, `scalars.mjs` |
| Arithmetic and casts | Core models u8/u32/usize, checked/wrapping add/sub/mul/div/rem, comparisons and casts; shared JS currently admits checked **u32 add/sub** only | u32 add/sub, comparisons, Boolean not; other widths/casts refuse | u32 add/sub, comparisons, supported pure guards; other widths/operations refuse | u32 checked add/sub, `<`, `>`, equality; `u8` equality; limited identity casts. `emitter/src/scalar_bindings.rs`, `tools/scalars.mjs` |
| Exact BigInt AST literal | Prepared in restricted JS construction (#54); no new shared source-width admission at this revision | Gap | Gap | Do not infer production BigInt from the AST API |
| Named records and empty records | Immutable private positional records, typed construction/projection/update; fresh recursive public object conversion; **public record inputs refuse** | Local monomorphic acyclic named records, whole initialization and nested updates | Nominal records and empty identity metadata; internal structural products; product-containing public signatures refuse | Named JS objects; opt-in owned inputs. `tools/record_value_fixture.rs`, `llbc_records.mjs`, `record_values.mjs`, `empty_record_checks.mjs` |
| Products / tuples | Represented as private immutable record layouts; distinct from nominal records | Ordinary nonempty tuple admission not established | Internal monomorphic non-Unit products, constructors/projections and uncurry; record-valued loops implemented (#53) | No general tuple ABI; empty tuple Unit only |
| Control / checked effects | Typed branches/jumps/traps, simultaneous edge reads; backward edges use dispatch loop | Structured loops, outer break/continue, definite initialization | Automatic supported named loops, captures, nested state/results and source/codec/byte certificates | Structured loops and supported panic formatting. `tools/loop_fixture.rs`, `loop_checks.mjs`, `aeneas_loop_fixture.rs`, `aeneas_loop_checks.mjs` |
| Calls / recursion | Closed typed calls, saved caller arguments; ordinary JS recursion can exhaust stack | Local normal nongeneric reachable calls with cleanup-free unwind | Closed same-module monomorphic calls; pinned partial-fixpoint equations | Local calls; selected extern bindings. `tools/call_frontend_fixture.rs`, `call_frontend_parity.mjs` |
| References / mutable storage / aliases | **Gap:** no location, borrow, read/write or heap opcodes; immutable record update is not mutation | References/deref refuse; storage lifetime only tracks initialized by-value locals | Functional mutable-reference-backed shapes not admitted as general storage semantics | Supported record/owned collection references erase to JS object identity; see next section |
| Arrays | Gap: no array type or index opcode | Gap | Gap | u32 array aggregates; recognized checked indexing and array-to-slice operations; `src/host.rs::indexed_value`, `tools/byte_index.rs` |
| `u8`, `usize`, bytes / slices | Core scalar widths prepared; JS width/collection admission absent here | Gap | Gap | `&[u8]` public Uint8Array, len/index and scanner-specific generic loop recovery; see width/boundary details below |
| Enums / Option / TryFrom | No general sum type/opcode or host Option encoding | Gap for enum source; literal u32 matches do not imply enum admission | Aeneas `Result` is effect control, not a general Rust enum ABI | Fieldless local repr(u32), Option with owned subset, statically resolved TryFrom<u32> to Result<repr(u32) enum, ()>. `numeric_enum.rs`, `option_bindings.rs`, `try_from.rs`; fixtures `tools/numeric_enum.rs`, `try_from_enum.rs`, `typed_host.rs` |
| Vec / strings | Gap: no collection/string/UTF-8 or mutable element contract | Gap | Gap | Opt-in owned Vec new/len/push/index/index_mut/remove, String from/as_str and str UTF-8 len/is_empty/trim. `owned.rs::owned_call`, `src/todo.rs`, `tools/todo.mjs` |
| Host / DOM / callbacks | Gap: no foreign call/handle/callback/host contract | Closed local calls only | Closed same-module calls only | Explicit imports, optional checked typed host signatures; separate DOM wrappers and generated contracts. `src/host.rs`, `tools/typed_host.rs`, `test_typed_host.py`, `dom_boundary.mjs`, `test_dom_signature.py`, `browser-rust/` |
| Destructors / recovery / resources | No heap lifetime or destructor model; reference interpreter has diagnostic fuel | Reject arbitrary cleanup/drop/effects, generic/foreign calls | Reject unsupported binders/effects/types/module dependencies | General Drop/destructor/unwind/UB refuse. `tools/owned_drop.rs`, `tools/verify.py`, `emitter/src/emitter.rs::statements` |

For records/products, current fresh-source harnesses are
[`tools/verify_compilation_unit.py`](../tools/verify_compilation_unit.py),
[`tools/aeneas_record_checks.mjs`](../tools/aeneas_record_checks.mjs),
[`tools/aeneas_loop_checks.mjs`](../tools/aeneas_loop_checks.mjs) and
[`tools/llbc_records.mjs`](../tools/llbc_records.mjs). Their source/native/Core/Node,
TypeScript, Chromium and mutation checks have different coverage; none should be
collapsed into a claim that every feature above has all kinds of evidence.
The original broad scalar tests also contain intentional LLBC panic refusals.

## Reference, storage and alias contract needed next

### Actual legacy admission

`emitter.rs::value(Rvalue::Ref)` admits shared str/array borrows and a recognized
shared byte-slice reborrow. Mutable and two-phase mutable borrows of **local
named records** are admitted through validated field metadata. With
`owned_collections`, it additionally admits shared owned values and mutable
list/record references whose source/target owned types are supported. These
rules are structural subsets, not arbitrary Rust reference support.

`place` erases **read** dereferences to the underlying expression. Named field
projection then emits an object property. Direct dereference **writes** refuse;
a field write can traverse a dereferenced record base and update its property.
A general `&mut u32` cell, reference return, interior-reference graph, raw pointer,
unsafe aliasing or reference-to-reference model is not established. `operand`
refuses general non-scalar Copy; moving a record transports its JS object, while
source code such as `task_copy` in `src/todo.rs` explicitly builds independent
records. An immutable shared-Core `Copy` is therefore not the legacy heap rule.

Concrete existing evidence:

- `src/update.rs::Counter::update` and `update_mut` exercise a local mutable
  record passed to a method, then observed by the caller.
- `src/todo.rs::edit`, `set_all`, and `change` borrow vector elements as records
  and mutate their fields; `push`/`remove` mutate the vector itself.
- `src/todo.rs::view`, `snapshot`, `restore` explicitly rebuild values;
  `tools/todo.mjs` checks that old views/snapshots and restored inputs remain
  isolated. These checks are not a theorem that all legacy records deep-copy.
- `tools/record_value_fixture.rs` deliberately reconstructs separate records;
  `tools/record_values.mjs` and `llbc_records.mjs` check public output isolation
  for the immutable shared paths.

### Public mutation and errors

Legacy `emit` validates declared public arguments in source order.
`owned_public_arg` admits references to supported records/lists and checks their
shape recursively, then passes the original object through: there is no entry
clone, freeze, ownership transfer or cross-argument alias check. Missing
arguments fail their guard; extra JS arguments are ignored. Scalar boundaries
reject nonprimitive/noninteger values without numeric coercion, and accept `-0`.
Record/list predicates access properties, so getters/proxies can execute; the
primitive hostile-object noncoercion tests do not establish inert object reads.

Mutable object writes occur at their source statement positions. A later
checked overflow/panic can leave earlier writes visible to a raw JS caller;
there is no rollback. `assignment` and the readable-local coalescing rules must
retain effect order. Indexing checks precede element access. General unwinding,
destructors, recovery and transactional updates are not admitted.

A Rust function with two `&mut` arguments has disjointness obligations; a raw JS
caller can supply the same structurally valid object twice to today's legacy
wrapper. This audit establishes **absence of an alias check**, not a verified
policy for such callers. Root must decide the new boundary policy explicitly.
Nested alias graphs and getters introduce the same issue inside one object.
Do not promise arbitrary foreign-object alias safety from valid-Rust tests.

### Shared contract decisions, owned by main integration track

These are required design questions, not proposed new Core definitions:

1. Distinguish immutable values from stable storage identities and typed places.
   Specify root/local/field/index locations and what a read, move, borrow and
   write mean. Preserve source ownership restrictions; do not replace arbitrary
   references with whichever object representation a backend happens to use.
2. State lifetime/initialization and reborrow rules. Current `StorageLive/Dead`
   gen/kill and immutable field reconstruction are insufficient for partial
   record initialization, moved subfields or references held across calls/loops.
3. Specify sequencing of place/index evaluation, bounds checks, reads, calls,
   writes and traps. Preserve simultaneous Core edge transfers and saved caller
   operands; error observation includes any earlier public mutation.
4. Define permitted public mutable inputs, deep shape validation, object identity,
   alias rejection/assumptions, snapshots and host reentrancy before adapters
   target this contract. Keep ordinary by-value record output conversion separate.
5. Decide whether initial admission is record-only, with scalar cells, vector
   elements/reallocation, slices and escaping references staged as explicit gaps.
   Each admitted source shape needs extraction and failure-path evidence.

[`tools/conformance/README.md`](../tools/conformance/README.md) lists minimal
probes for those decisions, with bounded legacy/native results and a separate
unexecuted scalar-cell gap. They do not establish shared admission. The fresh
Aeneas output returns changed borrowed records only on success: ordered public
mutation before panic cannot be recovered by function-return copyback alone.

## Widths, bytes and scanner boundaries

Legacy `constant` parses U8/U32/Usize literals through **u32**, with an additional
u8 range check. Its admitted u32→usize and u8→u32 casts are identity expressions.
Lengths and indices stay JS Number. Public primitive `usize` and `u8` arguments
are not admitted by `public_type`; this is not a full usize64/BigInt ABI.

`Helper::Bytes` accepts `instanceof Uint8Array` with length at most u32::MAX.
That guard is not a cross-realm intrinsic-brand check or an immutable snapshot
of the backing buffer. `Helper::Index` checks `index >= length` before reading;
its lower bound/integrality rely on admitted source representations, not an
arbitrary public index. A future full-width usize64 path must compare full
bounds **before** Number conversion, even if ordinary small indices use Number.

`byte_loop.rs` recognizes a validated same-slice, same-offset guarded prefix,
with exact scalar widths, std call identities and a checked u32 increment.
Writes, different slices, extra uses/calls/control effects or unrecognized shapes
leave normal lowering. `emitter.rs::loop_guard` retains effectful guards in
`while (true)` form. `tools/guard_order.rs/.mjs` explicitly exercise overflow on
the final false guard and continue, and a different shorter slice which must
still panic. `tools/scanner.mjs`, `scanner_native.rs`, `src/scanner.rs` and
`SCANNER.md` supply the existing native/replay evidence. These compiler rules
are distinct from handwritten `scanner_reference.mjs` and transport/UI code.
No scanner timing was collected for this inventory.

## Admission, resources and validation limits

Manifest roots/exports are explicit; LLBC dependencies resolve by declaration
ID, Aeneas dependencies by full selected-module name. Duplicate/ambiguous roots,
unknown types/targets, malformed arity and unsupported effects refuse before
printing. Both branches are inspected; unreachable source syntax is not an
escape hatch around admission. Supported checked computations execute even if
their result is discarded.

Current bounds include 256 functions and record layouts, LLBC 128 Core blocks,
Aeneas 127 allocated-block budget plus entry, 4096 scalar-expression budget,
and explicit recursive/dependency/state/type depth limits. See actual constants
in `scalar_core.rs`, `scalar_core/cfg.rs`, `llbc_unit.rs`, `aeneas_core.rs` and
`proof/ExportAeneasScalar.lean`; they are admission/resource policy, not Rust
semantic bounds. The legacy owned type traversal has depth 8. Diagnostic Core
step limits are not runtime JS loop termination guarantees. Ordinary recursive
JS calls remain stack-limited; admitted block/functional loops use dispatch.

Small Lean models and automatic Aeneas source/codec/exact-byte certificates use
kernel checks without new custom axioms or sorry. They do not prove Charon/Rust
extraction, actual TypeFact preservation, alias/heap lowering, native JS numeric
representations, Core/Oxc/printer preservation or host/minifier bridges.
`SHARED-UNITS.md` identifies proof scope per stage; tests and passing certificates
must not be described as complete Rust→JavaScript verification.

## Prioritized integration map

1. Agree the storage/place/borrow and public-mutation policy above, then admit
   the narrow local-record case evidenced by `src/update.rs`. Preserve all
   existing immutable record and loop certificates/tests.
2. Add source/native/JS probes for projected record borrows, calls and panic
   after mutation. Only after the contract is stable, let LLBC and Aeneas
   adapters target it independently. Aeneas functional borrow returns need an
   explicit connection to mutable source effects, not a benchmark adapter.
3. Integrate scalar widths/casts against one canonical representation contract.
   BigInt literal construction is prepared here; backend/frontend width support
   from other branches must be tracked as separate revisions and gates.
4. Add arrays, bytes and slices with typed indexing and bounds semantics before
   porting scanner optimizations. Reuse `byte_index`, `guard_order`, and scanner
   fixtures; add full-width index frontiers when usize64 becomes admitted.
5. Stage Vec/string/Option/enums, then checked host/DOM/callback and mutable public
   inputs. Existing application adapters are evidence and integration clients,
   not shortcuts around missing Core semantics.

CI/cache/proof-performance work (#48/#51/#52), Python tooling removal and general
compiler preservation proofs are separate milestones. This inventory changes no
compiler, proof, build gate, benchmark, production import or packaging behavior.
