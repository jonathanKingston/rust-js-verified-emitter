# JavaScript translation validation

The build checks certificates connecting the exact generated JavaScript to the
Aeneas model of the Rust source from the same build. The Rust emitter is not
trusted by these checks. They validate each shipped artifact; they are not a
proof of the emitter in general or of an ECMAScript engine.

All four certified counter builds are checked by one general symbolic executor whose
soundness is proved once (see [A symbolic executor for emitted
exports](#a-symbolic-executor-for-emitted-exports) below). The scanner still has
its own reference AST and interpreter; it moves to the same executor once that
covers loops.

## Assumptions shared by every certificate

The target semantics is `proof/JsCore.lean`, an abstract semantics for the
accepted JavaScript subset that is fuzzed against Node (below). It does not
formalize IEEE-754 or prove that a browser implements ECMAScript. Reading a
result as a claim about browser execution assumes:

- Standard JavaScript behaviour for function calls, lexical locals, branches,
  returns, fresh objects, ordinary data properties, and the unmodified built-ins
  the input guards use (`Number.isInteger`, `typeof`, `instanceof Uint8Array`,
  the error constructors).
- Rust, Charon and Aeneas faithfully produce the checked source model. The
  validators compare against the model generated in the current build, not a
  handwritten replacement for it.
- Lean's kernel and the standard axioms reported by `#print axioms` are sound.

The certificates do not cover `host.mjs`, TypeScript declarations, the event
handler, DOM rendering, npm formatting, resource exhaustion in a real browser,
or hostile modification of the page environment. The page-level induction over
click events remains future work.

## Running and testing

Use the pinned toolchain setup in `README.md`, then run:

```sh
bash tools/build.sh /path/to/aeneas-bundle
```

The build compiles the models and validators, generates and kernel-checks every
artifact certificate, and runs the mutation tests below.
`python3 tools/verify.py --aeneas-dir ... --chrome ...` runs this build plus the
existing scalar, native differential, TypeScript, rejection and browser checks.

## Complete scalar units from Aeneas

PR 6 adds a frontend-independent compilation unit and complete Oxc module
construction. The Aeneas extractor emits a typed, indexed functional tree with a
kernel-checked source-equivalence and exact-JSON certificate. The counter unit
is checked, like the other counter builds, by the symbolic executor below. The
compiler interfaces do not assume counter names or parameter positions. See
[shared units and remaining proof obligations](emitter/SHARED-UNITS.md) for the
precise scope.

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

The four counter certificates use the same JavaScript semantics, checked
against Node. The scanner still uses its own validator. Its generated module
also runs through the differential suite.

It covers the syntax the emitter, the Lean scalar runtime and the input guards
print: imports and exports, function declarations, block-scoped `let` and
`const`, assignment and `+=`/`-=` to locals and object fields, `if`, labelled
`while`, `switch` with fall-through, `break`, `continue`, `return`, `throw`,
calls, object literals, fixed dense literals, `void 0`,
`Uint8Array` length and indexing, `+`, `-`,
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

- 51 programs outside the subset must be rejected, including automatic
  semicolon insertion, loose equality, fractions, legacy octal, duplicate
  declarations, invalid `break`/`continue` and `__proto__` keys.
- Seven dense-object cases must agree with Node, including aliasing and updates.
- 200 calls each of the production counter, shared LLBC counter and scanner on valid and
  invalid inputs must agree, value for value and throw for throw.
- 3,000 random, type-directed programs (three functions with loops, labelled
  jumps, switches, records, byte slices, guards and the real `scalar.mjs`) must
  agree whenever the specification gives an answer. The generator stays inside
  the model, so at most 2% may be stuck. Each exported function returns a trace
  of the statements it ran.

`tools/js_core_mutants.mjs` first checks the unchanged specification, then
plants 21 semantic bugs one at a time. Run the complete set after changing
the specification or generator.

```sh
node tools/js_core_mutants.mjs --cases 3000 --scalar dist/scalar.mjs \
  --counter dist/counter.mjs --scanner dist/scanner.mjs --scalar-add dist/scalar-add.mjs
```

Each differential detection needs a completed batch and a concrete pair
of different answers. A signal, runner failure or incomplete report fails
the check. A run that only exceeds the stuck or fuel budget is inconclusive.
The separate [scope check](tools/fixtures/JsCoreScopeProbe.lean) compares
the locals visible after a block with Node. It also requires the outer write
to survive. The report distinguishes a detection by this check from a
difference in the ordinary function results. The normal build tests
the accounting rules and elaborates the scope probe. The full mutation
run is a separate serial check.

## A symbolic executor for emitted exports

`proof/JsCoreSym.lean` is the validator built on JsCore. `symExport` takes a
program parsed by `JsCore.Parse` and an export, runs the export symbolically and
returns the scalar tree it computes: checked `u32` addition and subtraction,
comparisons, strict equality, `!`, Boolean branches and `u32` let-bindings (the
scalar subset of the trees Aeneas exports, `proof/JsCoreScalar.lean`). It
follows what the emitters print:

- `let` and `const` locals, including locals declared without a value and
  assigned later, with JavaScript's block scoping;
- `if` with or without `else`, where a branch may fall through to the
  statements after it;
- calls to any function of the program, local or imported (such as
  `./scalar.mjs`), which are inlined; the checked `u32` helpers and the `u32`
  and `bool` entry guards are recognised by shape instead, in each of the
  spellings the emitters print;
- object literals, field reads and field writes, tracked in a symbolic heap, so
  a record passed to a function and mutated there is followed exactly.
- dense literal arrays with existing literal-index slots. Each allocation
  retains its kind and address, so a write through one alias is visible through
  another. Holes, length writes, growth and dynamic dense indexing remain
  outside the supported fragment. Literal computed property names are checked
  for duplicates and reserved prototype keys.

Anything else makes it return `none`. Nothing in it is specific to one program.

`symExport_sound` (`proof/JsCoreSymSound.lean`) is proved once, for every
program. If `symExport` computes a tree, then for every argument list a caller
can pass, calling the export under the JsCore semantics either:

- throws, when some argument is missing or not of its parameter type
  (including out-of-range numbers, strings, `null` and objects), or
- returns exactly the tree's value, or throws exactly where the tree panics.

JsCore's interpreter takes a fuel bound. `proof/JsCoreMono.lean` proves that any
answer other than running out of fuel is final, so the theorem says *some* fuel
gives the answer and every larger fuel gives the same one. The proofs use no
`sorry`, no `native_decide` and no axioms beyond Lean's standard three.

`Tree.canon` puts trees in a normal form (comparisons face one way, a checked
operation returned at once is a leaf) and preserves their meaning, so a
certificate can compare the computed tree with the one Aeneas exported by
`decide`. `proof/AeneasJsCoreScalar.lean` reads an `AeneasScalar.Tree` as a
scalar tree and turns the soundness theorem into a statement about a model: if
the model succeeds with `n` exactly where the tree evaluates to `n`, the export
returns `n`.

### The counter builds

`proof/CounterSpec.lean` proves, once, that the tree Aeneas exported for
`CounterModel.update_count` computes the model, and derives what each build
needs from a single fact `Computes program path name`: the executor computes
that tree from the export. `proof/ValidateCounterJsMain.lean` writes one
certificate per build, checked entirely by Lean's kernel:

| Build | Certificate | Modules |
| --- | --- | --- |
| LLBC emitter | `CounterArtifact.lean` | `counter.mjs` and the `scalar.mjs` it imports |
| Core/Oxc backend | `CoreCounterArtifact.lean` | `counter-core.mjs` |
| Aeneas scalar unit | `AeneasCounterArtifact.lean` | `counter-aeneas.mjs` |
| Shared LLBC unit | `SharedLlbcCounterArtifact.lean` | `counter-shared-llbc.mjs` |

The [two-root manifest](shared-llbc-counter.json) selects `update_count` and
`update_mut` independently. The build emits the module twice. The full gate
compares both JavaScript and declarations with the native differential replay.
The earlier one-root alias fixture stays separate.

Each proves:

- `bytes_match` and `parses`: the shared parser reads the exact shipped bytes
  of every module. The parser runs in the kernel on the modules' characters, so
  compiled code is not trusted.
- `update_computes` and `update_mut_computes`: the executor computes the
  Aeneas tree from both exports.
- `update_implements_model` and `update_mut_implements_model`: for every `u32`
  and Boolean, calling the export returns the Aeneas model's result.
- `update_rejects` and `update_mut_rejects`: any other arguments throw.
- `update_mut_bounded`: composed with the Aeneas bounds proof, a count of at
  most 10 gives a result of at most 10.

These replace the reference ASTs and artifact-specific interpreters of
`CounterValidation.lean`, `CoreCounterValidation.lean` and
`ScalarCounterSyntax.lean`. `scalar.mjs` is now checked code rather than an
assumed contract, and the guards are run, not byte-matched.

`tools/test_counter_validation.py` mutates each build (14, 11, 12 and 10 edits plus
trailing code and a duplicated module per build). The shared LLBC suite also
changes the file after generation and requires the exact-byte theorem to fail.
The other mutations exercise arithmetic, comparisons, bounds,
branches, argument order, record writes and aliases, callees, guards, imports,
the helpers in `scalar.mjs`, newline-sensitive returns and extra statements.
Each must be refused, either by the parser or by the kernel refuting the
certificate's claim about the mutated bytes. Exporting `update` under the name
`update_mut` is accepted, correctly: both compute the same function.

The scanner still uses its own reference AST. It needs loops, `switch` and byte
arrays in the executor first.
