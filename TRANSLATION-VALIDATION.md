# Counter JavaScript translation validation

The build now checks a certificate connecting the exact generated `counter.mjs`
text to the Aeneas model from the same build. The Rust emitter is not trusted by
this check. This is a first, deliberately narrow translation-validation milestone,
not a proof of the general LLBC emitter or of an ECMAScript engine.

## What Lean checks

`proof/CounterValidation.lean` defines a parser, an executable interpreter, and
the semantic proofs. The parser consumes the entire module, including its import,
input guards, function bodies, and export mapping. It accepts a line-oriented
subset with explicit semicolons. It preserves line boundaries to reject automatic
semicolon insertion changes such as `return` followed by a newline. Decimal
literals and generated identifiers must have canonical spellings.

Acceptance currently requires equality with one explicit reference AST, including
the current function IDs and temporary names. This intentionally rejects many
equivalent programs. The reference AST is **not assumed correct**: Lean proves by
symbolically executing it that both public exports implement the freshly generated
Aeneas functions, for every `U32` input and Boolean direction. Changing this AST
requires rechecking that semantic proof. This is more restrictive than a general
semantic equivalence checker, but unlike a golden-text comparison it has a proved
connection to the source model.

The interpreter represents locals separately from a heap. Record allocation
creates a fresh heap entry; assignment of a reference preserves its address;
field writes update that heap entry. Thus the wrapper/method proof checks the
actual aliasing path through the allocated counter rather than replacing mutable
records with value copies. Calls receive fresh locals and share the heap. Returns
propagate out of branches. Execution has a fixed fuel bound of 64; the equivalence
proof checks that this is sufficient for the accepted counter program.

`proof/ValidateCounterMain.lean` reads the generated file and writes a certificate
containing its exact text as a Lean string. A separate Lean invocation checks:

- `CounterArtifact.bytes_match`: the embedded text equals the independently read
  browser artifact (`include_str "../../dist/counter.mjs"`). Staging mirrors the
  repository layout so the same certificate can be rechecked against `dist/`.
- `CounterArtifact.characters_match`: an explicit character list reconstructs
  that exact text. Kernel evaluation checks this bridge so that parsing need not
  repeatedly expand UTF-8 conversions.
- `CounterArtifact.parses`: the embedded text parses to the proved reference AST,
  established by rewriting through the character-list bridge and kernel reduction
  of the parser. The explicit list is checked input data, not a trusted tokenizer.
- `CounterArtifact.update_implements_model`: execution of the exported `update`
  agrees with `CounterModel.update_count`, with the result represented as a JS
  numeric value.
- `CounterArtifact.update_mut_implements_model`: the corresponding result for
  `update_mut`, including allocation, shared object references, and mutation.
- `CounterArtifact.update_mut_bounded`: composing the equivalence theorem with
  the existing Aeneas bounds proof establishes normal termination and a numeric
  result at most 10 when the initial count is at most 10. Non-negativity follows
  from the `U32` representation.

The IO driver's Boolean preflight check is not a trusted proof. A forged output
certificate must still pass the kernel's independent parse-equality check. There
is no `sorry`, new axiom, or `native_decide` in this validation path. The build
prints theorem axioms and keeps the checked certificate at
`proof/generated/CounterArtifact.lean`. It publishes generated browser files only
after validation succeeds.

## Remaining assumptions

The target interpreter is an abstract semantics for the accepted JavaScript
subset. Its numeric values are mathematical `U32` values, and its scalar calls
use Aeneas's checked arithmetic contracts. It does not formalize IEEE-754 or prove
that a browser implements ECMAScript. Interpreting this result as a claim about
browser execution assumes:

- JavaScript numbers faithfully represent the relevant `u32` integers, and the
  imported `scalar.mjs` functions implement the modeled comparisons and checked
  arithmetic. The existing scalar expression proof and BigInt tests support
  this boundary; the new certificate embeds the counter module, not `scalar.mjs`.
- Standard JavaScript behavior for function calls, lexical locals, branches,
  returns, fresh objects, ordinary data properties, and unmodified built-ins used
  by the input guards. The public inputs are valid `u32` numbers and Booleans.
- Rust, Charon, and Aeneas faithfully produce the checked source model. The
  validator compares against the model generated in the current build, not a
  handwritten replacement for it.
- Lean's kernel and the standard axioms reported by `#print axioms` are sound.

The certificate does not cover `host.mjs`, TypeScript declarations, the event
handler, DOM rendering, npm formatting, arbitrary external object inputs, resource
exhaustion in a real browser, or hostile modification of the page environment.
In particular, the page-level induction over click events remains future work.

## Running and testing

Use the pinned toolchain setup in `README.md`, then run:

```sh
bash tools/build.sh /path/to/aeneas-bundle
```

The build compiles the model and validator, generates and kernel-checks the
artifact certificate, and runs `tools/test_validation.py`. The mutation checks
reject altered arithmetic, comparisons, bounds, branches, object writes and
aliases, callees, exports, guards, imports, newline-sensitive returns, ambiguous
numeric spellings, missing semicolons, extra statements, trailing effects,
duplicate modules, and truncation. A separate test bypasses the IO preflight and
asks the kernel to accept a forged parse certificate; it must fail.

`python3 tools/verify.py --aeneas-dir ... --chrome ...` runs this build plus the
existing scalar, native differential, TypeScript, rejection, and browser checks.

## Opt-in Core/Oxc counter artifact

PR 5 adds a separate `CoreCounterValidation.lean` parser/reference AST and
`CoreCounterArtifact.lean` exact-byte certificate for `dist/counter-core.mjs`.
It reuses the interpreter and the Aeneas model above, proving both exports and
the mutable wrapper's bounds corollary. The complete arithmetic-helper preamble
is byte-checked and interpreted through existing mathematical primitive contracts;
this does not establish native ECMAScript arithmetic/Error semantics. Seventeen
mutations and a forged certificate exercise the new validator. The original
validator and artifact remain unchanged. See [scalar admission and remaining
proof obligations](emitter/SCALAR-CORE.md) for the precise scope.

## Complete scalar units from Aeneas

PR 6 adds a frontend-independent compilation unit and complete Oxc module
construction. The Aeneas extractor emits a typed, indexed functional tree with a
kernel-checked source-equivalence and exact-JSON certificate. The counter unit
then receives its own exact-JavaScript certificate for both configured exports
and bounds, using the shared fail-closed syntax parser. Profiles and reference
ASTs remain artifact-specific; the compiler interfaces do not assume counter
names or parameter positions. The existing Core certificate explicitly unfolds
the shared parser in its character-list bridge. See [shared units and remaining
proof obligations](emitter/SHARED-UNITS.md) for the precise scope.

## Scanner JavaScript translation validation

`proof/JsLoops.lean` extends the same approach to the structured-loop subset the
default emitter prints for the Markdown scanner. Its fail-closed, line-oriented
parser accepts labelled `while` loops, labelled and plain `continue`, `break`,
`switch` with literal cases and a default, `if`/`else`, `let` declarations,
typed-array `length` and integer indexing, `<` and `===` on numbers, `+=` with a
literal and the checked-add import. Its interpreter gives `switch` JavaScript's
fall-through semantics, matches `continue` labels against the enclosing loop and
evaluates the loop test before every iteration. Reading an undeclared local or
any value outside the modeled shapes is stuck rather than coerced. Numbers are
exact naturals, and `+=` at or above `2^53` is stuck.

`proof/ScannerJs.lean` fixes the accepted preamble (the import and the
`$bytes`/`$u32` guards) and one reference AST for `dist/scanner.mjs`. As for the
counter, the reference AST is **not assumed correct**. `expected_scan` executes it
symbolically for every byte list of length at most `u32::MAX` and every `u32`
phase and heading count. The result equals `scanBytes`, a byte-at-a-time state
machine, and heading-count overflow is a thrown exception. Execution uses fuel,
and any fuel of at least `10 * length + 20` gives that result. The loop proof is
an induction on the remaining bytes, with one lemma for a single iteration.

`proof/ValidateScannerMain.lean` writes `proof/generated/ScannerArtifact.lean`,
which the build checks with the kernel:

- `ScannerArtifact.bytes_match` and `characters_match` tie the embedded text to
  the independently read `dist/scanner.mjs`.
- `ScannerArtifact.parses`: the exact text parses to the reference AST.
- `ScannerArtifact.scan_implements_spec`: calling the parsed `scan` export
  computes `scanBytes`, or throws on overflow.

`tools/test_scanner_validation.py` checks that 22 mutations are rejected. They
change the loop bound and label, the indexed local, the offset increment, a case
label, a `continue` or a `break` (changing fall-through), strict equality, the
checked add, the phase reset, the byte guard, the import, the export and the
returned fields. Malformed numerals, a missing semicolon, an undeclared local, an
extra statement, `return` followed by a newline, trailing code, a duplicated module
and truncation are also rejected. The kernel also rejects a forged parse certificate.

This certificate covers the shipped scanner text, not the emitter's general loop
lowering or its readability rewrites. The same JavaScript assumptions as the
counter apply. In addition, the chunk is a genuine `Uint8Array` whose length and
contents are stable during the call, and `addU32` implements checked addition
(see [EMISSION-PROOF.md](EMISSION-PROOF.md)).

### Connection to the Aeneas scanner model

`proof/ScannerValidation.lean` proves that `scanBytes` is the Aeneas model of
`src/scanner.rs`, generated by the same build. `body_spec` covers one iteration of
`MarkdownModel.scan_loop.body`. It handles the `usize` casts, the in-bounds
`Slice.index_usize`, the checked offset increment, the four byte arms and the
checked heading increment, including its `integerOverflow` failure. `loop_rel`
unfolds Aeneas's `loop` once per byte, by induction on the bytes still to read.
`model_spec` then gives, for every chunk of at most `u32::MAX` bytes and every
`u32` state, `toJs (MarkdownModel.scan chunk phase headings) =
resultValue (scanBytes ...)`. Here `toJs` maps a model result to the returned
record, a panic to a thrown exception, and divergence to a stuck evaluation.

The certificate therefore also states:

- `ScannerArtifact.scan_implements_model`: calling the shipped module on the chunk's
  bytes and the two `u32` values gives `toJs` of the Aeneas model.
- `ScannerArtifact.scan_bounded`: composed with `ScannerBounds.scan_bounded`, a
  valid phase and room for one heading per byte give a normal return with a
  phase in `0..=2`.

These rely on Rust, Charon and Aeneas producing a faithful model, as the counter
results do.

### Streams and the heading count

`proof/ScannerSpec.lean` states what the scanner computes independently of the
state machine. `markers` counts `# ` at the start of an LF-delimited line by
direct recursion on the bytes. `scanBytes_count` proves that a scan adds exactly
`markers` of the bytes the incoming phase stands for plus the chunk. Phase 0 is a
line start, phase 1 a line-start `#`, and phase 2 any other partial line. The scan
panics exactly when the total exceeds `u32::MAX`. `scanChunks_flatten` shows that
scanning chunk by chunk equals scanning the concatenation. This includes a split
between `#` and the space.

`runChunks` drives a parsed module the way a caller does: it calls `scan` once per
chunk and passes the returned `{ phase, headings }` to the next call. The
certificate adds:

- `ScannerArtifact.stream_implements_spec`: for any chunking with each chunk at
  most `u32::MAX` bytes, driving the shipped module gives `scanBytes` of the
  whole stream.
- `ScannerArtifact.stream_counts_markers`: from phase 0 and count 0 it returns
  `markers` of the whole stream, or throws exactly when that exceeds `u32::MAX`.

## One JavaScript specification: JsCore

The counter and scanner validators each bring their own JavaScript interpreter,
and nothing checks either one against a real engine. `proof/JsCore.lean` is the
first step towards a single, tested specification that a general validator can
check every emitted module against.

It covers the syntax the emitter, the Lean scalar runtime and the input guards
print: imports and exports, function declarations, block-scoped `let` and
`const`, assignment and `+=`/`-=` to locals and object fields, `if`, labelled
`while`, `switch` with fall-through, `break`, `continue`, `return`, `throw`,
calls, object literals, `Uint8Array` length and indexing, `+`, `-`,
comparisons, strict equality, `!`, `&&`, `||`, `typeof`, `Number.isInteger`,
`instanceof Uint8Array` and `new Error(...)`. Unlike the existing validators,
the guards (`$u32`, `$bool`, `$bytes`) and `scalar.mjs` are ordinary code here,
not a byte-checked preamble and modeled helper contracts.

The model is exact where it answers and **stuck** where it does not model
JavaScript. Numbers are integers and `+`/`-` are exact up to `2^53` in
magnitude. Operators never coerce. A missing own property is stuck, except that
reading from `undefined` or `null` and writing to a primitive throw a
`TypeError`, as strict-mode JavaScript does. Locals cannot shadow each other.
`undefined`, `Number`, `Uint8Array` and the error constructors are assumed to be
the unmodified built-ins. `proof/JsCoreParse.lean` is fail-closed: it needs
explicit semicolons, rejects a line break after `return`, `throw`, `break` and
`continue`, accepts only canonical integer numerals of at most `2^53` and
escape-free strings, and enforces JavaScript's load-time errors (duplicate
declarations and parameters, jump targets, exports and imports).

`tools/js_core_fuzz.mjs` checks the specification against Node in the build:

- 42 programs outside the subset must be rejected, including automatic
  semicolon insertion, loose equality, fractions, legacy octal, duplicate
  declarations, invalid `break`/`continue` and `__proto__` keys.
- 200 calls each of the shipped counter and scanner modules on random valid and
  invalid inputs must agree, value for value and throw for throw.
- 3,000 random, type-directed programs (three functions with loops, labelled
  jumps, switches, records, byte slices, guards and the real `scalar.mjs`) must
  agree whenever the specification gives an answer. The generator stays inside
  the model, so at most 2% may be stuck. Each exported function returns a trace
  of the statements it ran.

`tools/js_core_mutants.mjs` checks that the fuzzer has teeth. It plants 21
semantic bugs in the specification one at a time (wrong comparison, wrong jump
target, lost field write, wrong `typeof`, and so on), and the fuzzer must fail
on every one. It takes about a minute per mutant and is run by hand when the
specification or generator changes.

## A general checker for scalar exports

`proof/JsCoreScalar.lean` is the first validator built on JsCore. Its input is a
module parsed by `JsCore.Parse` and a scalar tree: checked `u32` addition and
subtraction, comparisons, strict equality, `!`, Boolean branches and `u32`
let-bindings (the scalar subset of the trees Aeneas exports, which the Rust
emitter compiles). `checkExport` decides whether an export implements a tree.
It walks the export's body, follows tail calls into block functions, types every
local, recognises the emitter's checked-arithmetic helpers and the `u32`/`bool`
entry guards by their exact shape, and refuses anything else. Nothing in it is
specific to one program.

`checkExport_sound` (`proof/JsCoreScalarSound.lean`) is proved once, for every
module and every tree. If the checker accepts, then for every argument list a
caller can pass, calling the export under the JsCore semantics either:

- throws, when some argument is missing or not of its parameter type
  (including out-of-range numbers, strings, `null` and objects), or
- returns exactly the tree's value, or throws exactly where the tree panics.

The proof uses no `sorry`, no `native_decide` and no axioms beyond Lean's
standard three.

`proof/AeneasJsCoreScalar.lean` reads an `AeneasScalar.Tree` as a checker tree
and turns the soundness theorem into a statement about a model: if the model
succeeds with `n` exactly where the tree evaluates to `n`, the export returns
`n`.

The Aeneas counter (`dist/counter-aeneas.mjs`) is the first artifact checked
this way, replacing its reference AST and artifact-specific interpreter. Its
certificate, generated by `proof/ValidateAeneasCounterMain.lean` and checked
entirely by Lean's kernel (about 20 s), proves:

- `bytes_match` and `parses`: the shared parser reads the exact shipped bytes.
  The parser runs in the kernel on the module's characters, so compiled code is
  not trusted.
- `update_accepted` and `update_mut_accepted`: the general checker accepts both
  exports against the tree Aeneas exported for `CounterModel.update_count`.
- `update_implements_model` and `update_mut_implements_model`: for every `u32`
  and Boolean, calling the export returns the Aeneas model's result.
- `update_rejects` and `update_mut_rejects`: any other arguments throw.
- `update_mut_bounded`: the old bound, now for the shipped bytes.

`tools/test_aeneas_counter_validation.py` mutates the module 18 ways. Each
mutation must be refused, either by the parser or by the kernel refuting the
checker's acceptance of the mutated bytes.

The Lean-emitted counter (`counter.mjs`), the LLBC counter (`counter-core.mjs`)
and the scanner still use their own reference ASTs. They need the checker to
cover mutable locals, records and loops first.
