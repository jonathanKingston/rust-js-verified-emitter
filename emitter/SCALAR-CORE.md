# Opt-in LLBC scalar path (shared backend PR 5)

`core-counter-bindings.json` selects `scalar_core_root: "update_count"`.
The normal build also emits `dist/counter-core.mjs`; ordinary counter output and
bindings remain unchanged. Both public counter exports use this selected kernel.
The mutable record method/wrapper, public input guards, and declaration emitter
still use the existing LLBC emitter. Only the selected pure scalar function body
passes through LLBC → validated Core IR → restricted builders → Oxc AST/codegen.

Selection must resolve uniquely to a local, nonexternal normal declaration.
The adapter accepts u32/Boolean signatures and locals, typed constants, initialized
local copies/moves, Boolean not, equality/inequality, unsigned less/greater,
checked u32 addition/subtraction, Boolean branches, assignment, storage markers,
validated local fake reads and return. Generic/variadic signatures, projections/references, records, calls,
loops, other arithmetic and unsupported effects fail before writing an artifact.
Original statements are checked even behind early returns. An explicit 128-block
budget bounds continuation duplication; this is an initial admission policy.

Branch continuations become forward-only Core blocks with explicit parameters.
Generated private functions transfer saved values through argument evaluation,
so simultaneous updates do not overwrite earlier operands. The backend emits all
instructions in order, including unused checked operations. Only typed u32 Numbers and Booleans enter this private ABI. Existing public
guards reject foreign/coercible inputs, while accepting negative zero; this path
preserves the legacy counter's observable signed-zero behavior. The mathematical
Core interpreter does not distinguish the two zero representations. Checked add
and sub use exact Number arithmetic in their bounded range, testing overflow or
underflow before returning. Overflow throws native `Error("Rust panic")`, matching
the existing public panic policy. The new closed builder intrinsic constructs
this error from AST; it does not accept arbitrary globals, source or Oxc nodes.
PR 4's separate thrown-token addition API keeps its original contract.

## Validation

The standard `tools/verify.py` exercises a freshly extracted, renamed Rust scalar
fixture through native Rust, the Core reference interpreter and generated Node
execution; it checks unsupported effects and missing/non-scalar roots refuse.
Counter checks compare both exports with native Rust and the unchanged legacy
artifact over boundary cases and 4,000 seeded full-width values with both flags,
including hostile inputs and SameValue zero checks. A real Chromium document
checks the opt-in module. Backend tests separately cover branch arguments,
simultaneous transfer, overflow/underflow and panic representation.

The shared scalar corpus generates Rust functions that combine typed
comparisons, short-circuit branches, local updates and checked arithmetic whose
result is discarded. Native Rust and the Core interpreter provide reference
results and traps for the four legacy local-output configurations and the
opt-in Core/Oxc path. Every Oxc-built module must also reparse to the constructed
syntax tree before the builder returns it.

`proof/CoreScalarJs.lean` proves model-level lowering for arbitrary lists of
scalar blocks. It covers instruction order, the first panic, branch selection,
and evaluating block arguments before installing the callee's locals. The
theorem uses normalized identifiers and modeled Number operations. Connecting
those models to the Rust adapter and concrete JavaScript AST remains open.

`CoreCounterValidation.lean` parses the complete mixed counter artifact into the
existing counter interpreter. Its fixed preamble checks the exact guard and
AST-built arithmetic-helper bytes; all remaining functions, branches, calls,
record operations and exports are parsed fail-closed. Generated names are checked
against their complete spelling, separate from legacy variable/function names.
`ValidateCoreCounterMain.lean` emits `CoreCounterArtifact.lean`, tying the parsed
program to the actual `dist/counter-core.mjs` bytes using kernel-checked reduction.
The certificate establishes both exports' agreement with the existing Aeneas
counter model and its bounds theorem. Seventeen mutations test parser refusals
and independently forged certificates; the original certificate checks remain.

This is artifact-specific translation validation, not a general LLBC-to-Core
preservation theorem. The parser interprets the exact checked-helper preamble
through existing mathematical primitive contracts. Native ECMAScript arithmetic,
heap/Error behavior, the concrete Oxc AST/printer, Charon/frontend correctness,
and correspondence between the Rust adapter and its source semantics remain
open. Lean uses only its existing standard axiom ledger, with no custom axioms
or sorry. Tests and these certificates do not complete Rust-to-JavaScript proof.

Next steps are general LLBC/Core simulation and value/environment correspondence,
concrete AST/JavaScript primitive semantics, then wider operations/control flow.
The opt-in path deliberately does not migrate production defaults or lower
records/references into scalar Core IR.
