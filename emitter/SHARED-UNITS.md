# Shared scalar compilation units (PR 6)

Both scalar frontends now return `core_ir::CompilationUnit`. A unit contains
validated Core functions, named exports referring to function IDs, and the
explicit `CheckedRustScalars` boundary policy. It has no source-language flag,
application name, fixed argument positions, JavaScript fragments, or Oxc nodes.
The unit constructor checks export identity and references; each backend admits
its supported signatures and operations. A future Wasm backend would consume
this unit directly, independently of Oxc. No Wasm backend is implemented here.

`scalar-unit-emit FRONTEND INPUT MANIFEST.json OUTPUT.mjs` selects `llbc` or
`aeneas`. Frontend selection happens before backend invocation. The existing
`llbc-emit-js` CLI and default application imports are unchanged.

A manifest selects roots and names their exports, for example:

```json
{"roots":["choose","flag"],"exports":[{"name":"calculate","function":0},{"name":"enabled","function":1}],"boundary":"checked_rust_scalars"}
```

Function IDs index the selected roots. Multiple exports may refer to the same
function. This is an explicit application configuration, not a compiler rewrite
of mutable functions. The counter manifests expose the pure kernel under both
demo export names; the counter certificate checks agreement with both source
entry points. Legacy record/reference emission remains separate.

## Whole-module JavaScript construction

`backend_js::lower_unit` allocates one restricted `ModuleBuilder` and symbol
supply for the entire module. Admission helpers, checked arithmetic helpers,
Core block functions, checked export wrappers, and named exports are all AST
built. The final source is generated once by Oxc. There is no concatenation of
kernel source with legacy wrappers. PR 5's private-kernel API reuses the same
internal block lowering and keeps its generated output unchanged.

The two new builder intrinsics admit only primitive u32 Numbers or Booleans.
They construct fixed `Number.isInteger`, `typeof`, `RangeError`, and `TypeError`
AST operations, with no caller-selected global/member/constructor access.
Foreign objects are rejected without coercion. JS accepts negative zero and
preserves its observable arithmetic/copy behavior; the mathematical Core model
does not distinguish zero signs. Declared arguments are checked in order;
missing arguments reject and extra JS arguments are ignored. Checked arithmetic
throws `Error("Rust panic")`. These contracts assume the standard builtins.

Current backend admission is acyclic u32/Boolean scalar Core with checked add/sub,
comparisons, literals/copies/not, branches/jumps and returns. It emits a function
per block and retains conservative value transfer. Helpers may be duplicated
between distinct functions, and guards are emitted even for an unused scalar
kind. This PR establishes composition and correctness checks, not optimal size
or performance. There are no new browser performance claims.

## Aeneas admission and interchange

The Lean exporter reads elaborated expressions from an explicitly selected module
and declaration. It accepts explicit u32/Boolean parameters in any order and
arity (up to 16), and `Result u32` or `Result Bool` results. Parameters use numeric
signature positions. Supported forms are parameter/literal returns, checked u32
add/sub results, and nested Boolean or unsigned less/greater branches. Calls,
binds/let effects, recursion, records, references, other widths/operations and
implicit/generic binders refuse. Tree depth, comparison-proof and Rust block
budgets are explicit initial resource limits, not semantic simplifications.

The closed version-1 JSON format contains `functions`, each with `name`,
`parameters`, `result`, and a tagged-array `body`. Atoms are `param`, `literal`,
and `boolean`; result nodes are `ret`, `add`, `sub`, and `branch`; conditions also
support `less` and `greater`. JSON is data. The Rust decoder checks the schema,
indices and literal bounds, lowers to Core, then invokes its validator. The LLBC
adapter uses PR 5's typed scalar lowering. Both adapters support explicit root
selection and reject ambiguous/duplicate roots and malformed export references.

## Validation and proof limits

The standard build adds separate `counter-unit-llbc.mjs` and
`counter-aeneas.mjs` modules, declarations, and `counter-aeneas.json`. Existing
pages continue importing the default counter. Functional verification loads both
new modules; TypeScript checks their declarations.

`AeneasScalar.lean` defines a small functional evaluator and general return/branch
facts. The untrusted exporter writes a separate certificate whose kernel-checked
`source_eq` relates the extracted tree to the actual Aeneas declaration, and
`json_matches` checks the exact interchange file. Neither evaluator nor format
assumes counter argument slots. Fresh Rust fixtures cover renamed functions,
reordered three-argument signatures, Boolean results and zero-argument constants.
Each extracted fixture receives its own source/JSON certificate. Negative tests
alter JSON and a matching source witness, and reject unsupported effects/widths.

The full counter module receives a second exact-byte certificate using the
existing abstract counter interpreter. `ScalarCounterSyntax.lean` shares the
fail-closed parser with PR 5; fixed profiles retain reviewed helper bytes, complete
symbol spellings and reference ASTs. This artifact-specific layer intentionally
mentions the counter. It checks both exports and their bounds corollary, with
17 mutations and an independent forged-certificate rejection. PR 5's certificate
and mutation tests remain in the gate.

No custom axioms or sorry are introduced. These checks do not prove the Rust
functional-to-Core adapter, unit validator, value/symbol mapping, Oxc printer, or
native ECMAScript Number/Error/guard behavior. Fixed helper bytes are interpreted
through mathematical primitive contracts. Tests, evaluator lemmas and the two
artifact checks do not complete Rust-to-JavaScript verification. Next proof work
is a general typed environment simulation into Core and a concrete Core/AST
preservation theorem, with a printing/ECMAScript bridge afterward.
