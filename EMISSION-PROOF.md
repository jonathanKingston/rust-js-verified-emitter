# Verified scalar emission

`proof/ScalarEmitter.lean` defines a source expression language and a JavaScript expression AST with separate evaluators. The source language has two input slots, literals 0 and 1, checked `u32` addition and subtraction, and a conditional that compares two expressions and evaluates only the chosen branch. The evaluators represent an arithmetic trap as `none`.

| Theorem | Guarantee |
| --- | --- |
| `lower_correct` | Evaluating the lowered JavaScript AST gives the same result or arithmetic trap as evaluating the source expression. |
| `printer_correct` | Parsing the emitted characters with sufficient fuel reconstructs the original JavaScript expression AST exactly. |
| `emission_correct` | Parsing and evaluating the emitted expression text gives the same result or arithmetic trap as evaluating the source expression. |

These theorems quantify over arbitrary expressions in the defined grammar. The expression parser reads the actual emitted strings using the rules for the JavaScript forms this emitter prints.

`tools/build.sh` checks the theorems and uses `proof/ScalarEmitMain.lean` to generate `dist/scalar.mjs`. The Rust compiler imports the module for checked addition, checked subtraction, and unsigned less-than and greater-than. The comparison bodies use the verified conditional to produce 0 or 1. The module wrapper converts that result to a JavaScript boolean. To check the core theorems on their own, run `lean -DwarningAsError=true --root=proof proof/ScalarEmitter.lean` from the project directory. Use the verification command in [README.md](README.md) to rebuild and exercise the actual outputs.

## Checked LLBC addition

The Rust emitter recognizes Charon's `BinaryOp::Add(Overflow::Panic)` with two
`U32` operands and a `U32` destination. The corresponding selection in
`proof/LlbcCheckedAdd.lean` is the source of both the JavaScript export and the
Rust constants for its import and call. Lean proves that the selection names
`addU32` and that parsing and evaluating its generated expression gives the
checked sum, including the modeled overflow trap.

`tools/build.sh` checks the proof and compares the generated bindings with
`emitter/src/scalar_bindings.rs`, which the emitter consumes. This file also lets
Cargo build the emitter on its own. The build rejects stale bindings and checks
that changing the Lean selection from addition to subtraction fails the proof.
The full suite also extracts a standalone Rust addition through Charon and runs
the resulting JavaScript on normal inputs, the maximum result, and overflow.

## Proof boundary

The JavaScript evaluator models the supported expression forms and the arithmetic contracts of the module's handwritten JavaScript helpers. The result for executed JavaScript assumes valid `u32` inputs and that JavaScript evaluation, the helpers, and the module wrappers implement those models. The build tests helper and wrapper behaviour directly with Node using a BigInt reference, including both arithmetic trap cases.

The checked-addition proof takes the decoded operation as its starting point. It
relies on Charon producing the expected LLBC and on the Rust decoder, width and
overflow checks, and call printer dispatching that case through the checked
bindings. It also relies on the JavaScript module loader and the implementation
of the runtime helper. Other operation mappings and the general control flow,
record, and host lowering remain outside this proof. The native differential and
Chromium tests exercise that integration. The emission theorems use only Lean's
standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The separate [counter translation validator](TRANSLATION-VALIDATION.md) checks the
current counter module's control flow, helper selection, calls, and record
mutation against its Aeneas model under an abstract JavaScript semantics. It does
not extend these general scalar theorems to arbitrary LLBC programs or verify the
host module.
