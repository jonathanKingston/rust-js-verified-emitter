# Checked u32 addition → Oxc (shared backend PR 4)

This isolated backend consumes `core_ir::ValidatedFunction`, constructs code with
PR 2's restricted builders, and uses Oxc AST/codegen/parser/scope checks through
`js-tooling`. PR 5 adds an explicit opt-in dependency from the LLBC emitter; default compiler
output remains unchanged. See [the scalar path](../../emitter/SCALAR-CORE.md).

## Admission and API

`lower_checked_u32_add(function, export_name)` accepts:

- A u32-only signature and one block ending in return.
- Ordered u32 literals, copies, and checked u32 additions.
- Any validated value IDs, parameter count, literals and operand arrangement
  within that subset, with no application/function/source fingerprint selection.

Unsupported signatures, blocks/terminators, widths, casts, comparisons and other
arithmetic—including wrapping add—return `LoweringError` before construction.
Every instruction is inspected and emitted, even an unused addition whose trap
must be preserved. The Core validator still establishes types, bounds and
preceding definitions. The new `ValidatedFunction::ir()` view is immutable;
mutating a raw clone requires validation again.

A module contains one private checked-add helper if any addition needs it, plus
one exported entry function. Literal/copy/parameter-return functions omit the
helper. Symbols are allocated hygienically, exports use separately validated
aliases, and output remains deterministic. There is no raw Oxc or JavaScript
fragment path in this crate.

The helper is assembled entirely from AST builders:

1. Bind the sum of its two parameters once.
2. If the sum exceeds `u32::MAX`, throw the private `CoreIR.Overflow` token.
3. Return the sum after that check.

The entry body emits each instruction as a fresh const in original order and
returns the selected value. No narrowing/bitwise/wrapping operation occurs.

## Private typed ABI

Generated exports require exactly the declared arity of **primitive canonical u32
Numbers**: integers in 0..=4294967295, with positive zero. This backend does not
validate arbitrary raw JS callers, coerce inputs, accept callbacks, or implement
the interpreter's argument-admission errors. Every successful addition has an
exact Number result; even an overflowing sum of two u32 operands is below 2^53.

`CoreIR.Overflow` is a private trap representation, not the production public
panic/Error ABI. A future checked boundary must admit inputs and translate traps
before exposing generated code publicly. Negative zero and malformed/foreign
inputs are outside this initial representation contract. No existing scalar
signed-zero or public failure policy is changed.

## Tests and verification

```sh
cargo test --locked --manifest-path crates/backend-js/Cargo.toml --target-dir target/lint
cargo clippy --locked --manifest-path crates/backend-js/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
```

Node loads generated modules directly. Differential tests compare zero, maximum,
overflow-frontier and seeded full-domain operands with the Core interpreter,
native Rust `checked_add` and an independent BigInt oracle. They cover chained
adds, sparse/reordered IDs, literal/copy paths, unused overflow, helper privacy,
helper omission/reuse, deterministic output and export-name injection refusals.
V8 independently checks generated syntax. Other operations/control/signatures
remain explicit refusal cases. Raw JS appears only in the test runner, not
maintained generated helper/runtime templates.

The backend has only local Core IR and js-tooling dependencies; Oxc remains
pinned to 0.162.0. Its own lockfile pins the dependency closure. PR 5 adds the emitter path dependencies and their pinned lockfile closure;
the backend and js-tooling Oxc pins remain unchanged. The standard lint, verification and
Lean build entry points include the new crate/models.

## Initial Lean proofs

`proof/CoreAddJs.lean` imports the existing CoreScalar model and proves:

- Helper overflow-guard semantics agree with checked Core addition.
- The mathematical sum of valid u32 operands lies within Number's exact-integer
  range (the actual IEEE/JavaScript correspondence is not proved).
- Successful helper results remain within u32 range.
- Literal/copy/add instruction lowering preserves results/errors in an abstract
  list-environment model.
- Ordered instruction-list lowering and final return preserve results/errors,
  including an error in a discarded-result instruction.

These six general lemmas are kernel-checked with warnings as errors and axiom
ledgers. No custom axioms or sorry are introduced. The list model uses positions;
actual arbitrary Core ValueIds and hygienic JS Symbols need a mapping theorem.

Still open: Rust admission/lowering correspondence, concrete helper AST structure,
Oxc binding/printer preservation, native Number arithmetic and the thrown-token
representation, frontend typing/effects and public boundary composition. These
are model proofs and execution evidence, not a verified Rust-to-JavaScript path.

## PR 5 private scalar DAG API

`lower_scalar_private` accepts validated acyclic u32/Boolean/Unit Core functions with
literals/copies/not, comparisons, checked add/sub, branches/jumps and returns.
It returns an unexported module and its generated entry name for composition
inside an existing checked wrapper. Unsupported operations and trap kinds other than explicit panic
refuse. Reverse declaration order satisfies conservative lexical admission;
explicit function arguments carry block values simultaneously. Native Rust-panic
Error helpers are AST-built and differ deliberately from PR 4's private token ABI.
See the emitter scalar-path document for integration tests and proof boundaries.

## PR 6 complete scalar modules

`lower_unit(&CompilationUnit)` consumes a frontend-independent collection of
validated functions, export references and an explicit boundary policy. All
helpers, wrappers, declarations and exports share one Oxc construction context;
no legacy source fragments are concatenated. The private PR 5 API reuses the same
internal lowering. See [shared units](../../emitter/SHARED-UNITS.md) for admission,
execution tests, proof limits and the future Wasm boundary.

## Typed Unit support

Private kernels also admit Unit literals, copies, block arguments, equality and
unit-returning control flow. `Expr::unit()` builds Oxc's `void 0` node without a
global `undefined` reference. Complete modules preserve primitive argument guards
on unit-returning exports, even when the kernel ignores the argument. Public Unit
arguments remain rejected, matching the existing emitter; private typed Unit
parameters are available for later call lowering. Declarations use `void` results.
Unit results do not remove preceding checked effects. Native tests and functional
source certificates cover this contract; the native JavaScript/printing bridge
and general Core-to-AST preservation proof remain open.

## Closed call graphs

Complete modules admit validated `Operation::Call` instructions through one
hygienic symbol per function entry. Private Unit parameters/results are preserved.
Call operands reference already evaluated SSA values; no argument expression is
recomputed. Source identity is absent from this backend. All member signatures
and operations must be supported, including unexported members.

A pure function-declaration group permits forward/mutual references and preserves
ordinary constant initialization restrictions. The existing call-free allocation
and emission path stays unchanged. Calls use native JS invocation and exception
propagation; interpreter fuel is never emitted. Physical stack/resource behavior
and general Core-to-AST correctness remain open. The two standalone private APIs
continue refusing calls because they have no closed module context.

The example `call-fixtures` and `browser/core-calls-test.html` are diagnostic
harnesses, not compiler frontend adapters or application packaging. The full
verifier emits their modules under ignored `target/browser-fixtures`, then checks
95 call/recursion cases in Chromium in addition to Node/native Rust controls.
Both source frontends now admit their supported closed monomorphic helper calls through this API.


## Immutable record values

Whole-unit lowering admits validated nominal records with u32/Boolean/Unit or
nested record fields. Private representations are dense arrays with statically
validated ordinal accesses. Updates construct a fresh array; they do not mutate
saved values. Validation-derived block type facts select each update's layout.
There is no arbitrary property-read or source-snippet API.

Public record results are converted to fresh named objects by one AST-built
helper per layout. Helpers support forward layout references through pure
function groups and create independent nested public values even when internal
immutable storage is shared. Computed string keys keep labels as data, including
prototype-sensitive spellings; source frontends still apply their own admission
policy. Public record parameters, unsupported widths and reference storage refuse.
The scalar-only allocation/emission path is unchanged.

The diagnostic record fixture is handbuilt Core, compared with independent native
Rust and the legacy emitter; it is not record source-frontend lowering. The LLBC frontend now lowers the by-value record subset; the Aeneas frontend also admits its supported by-value record subset. Tests cover private calls, snapshots,
copy isolation, empty records, signed zero, overflow, guard order and helper
privacy. Public declarations use a shared Rust printer with escaped field labels
and hygienic type aliases; runtime JS remains entirely Oxc built.

`CoreRecords.lean` supplies initial immutable-value model laws. Actual Core type
facts, array/object conversion, alias/heap/source mapping and printer/native-JS
bridges remain unproved. No record benchmark or new performance claim is made.

## Cyclic intraprocedural control

`lower_unit` and `lower_scalar_private` admit typed backward/self edges. Functions
with any backward edge use one AST-built dispatch loop, with fresh immutable
locals per selected block. An edge first snapshots the ordered operands into a
new argument array, then sets the numeric block selector and continues. Returns
and traps leave that invocation normally. No recursion or interpreter fuel is
introduced for block transfers. Calls inside a cyclic block remain native JS
calls; stack safety for source recursion remains open.

Forward-only functions retain their prior allocation and generated bytes. There
is no performance claim: the initial dispatch is a linear sequence of selector
tests and deliberately favors auditable control semantics. Tests and the browser
fixture use handbuilt Core, clearly separate from frontend extraction. The LLBC frontend
now lowers its supported scalar and by-value record loops to this control;
shared Aeneas `loop`/`ControlFlow` admission remains open. See `proof/CoreControl.lean` for
initial conditional simulation laws and the remaining proof gaps.
