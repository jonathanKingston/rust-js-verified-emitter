# Shared LLBC unsigned scalar admission

The opt-in complete shared-unit frontend now lowers Rust `u8`, `u32` and `usize`
values through the existing Core types and #58 unsigned backend. This includes
exact literals, copies/moves, unsigned casts and all six comparisons, alongside
the existing Boolean control flow, closed calls, loops and immutable record
fields/results. No Core types or JavaScript representation rules are redefined.
The legacy emitter and its selected `scalar_core::lower` kernel retain their
previous u32/Boolean/Unit admission. The Aeneas frontend is unchanged.

## Explicit source target

Charon 0.1.336 serializes `translated.target_information` as a target-keyed array.
`target_pointer_size` is measured in **bytes**. Shared LLBC compilation requires
one nonempty target identity with pointer size 4 or 8, maps it to Bits32/Bits64,
and passes that profile to both literal admission and Core unit validation.
Missing, multiple, malformed and unsupported targets refuse; there is no host
pointer-width guess or missing-metadata fallback. Charon `has_errors: true`
refuses. Synthetic decoder fixtures explicitly identify their metadata as
synthetic; they do not establish source-target provenance.

Unsigned literals carry both a width tag and a declared type. Admission requires
them to agree, accepts decimal digits only, parses without floating conversion,
and checks the full source-width bound before lowering. Casts are LLBC
`UnaryOp(Cast(target), operand)` operations and lower to existing Core casts.
Signed/floating/pointer casts and other unsigned widths remain unsupported.
`Le`/`Ge` are decoded explicitly rather than assuming Charon rewrites them.

## Public boundary and declarations

The existing backend admits primitive u8/u32/usize32 Numbers. usize64 admits
safe nonnegative Numbers or unsigned full-width BigInts, bounds-checks BigInts
before conversion, and normalizes small BigInts to Number. Canonical values use
Number through 9007199254740991 and BigInt above it. Identity, copies and widening
preserve Number `-0`; narrowing uses the backend's typed modulo helpers.

Declarations use `number` for u8/u32/usize32 and `number | bigint` for usize64,
including record fields and results. These TypeScript types describe primitive
representations; runtime guards enforce integer ranges and canonicalization.
Public record parameters remain outside the admitted boundary.

## Preserved refusals

Only existing checked u32 addition/subtraction are admitted. u8/usize arithmetic,
wrapping operations, other arithmetic, new unsigned literal-switch forms,
references/storage and unsupported effects refuse. Boolean/u32 switches remain
available. Arrays, bytes/slices as collections and source U64 are not introduced.

Before CFG reachability filtering, a typed preflight checks original rvalues
against declared locals. It reuses the ordinary rvalue admissibility checks with
a temporary all-locals environment, discards every temporary instruction, and
resets fresh IDs. This pass supplies no initialization or runtime state to real
lowering. Actual lowering still checks initializedness using its own environment.
Tests cover unsupported arithmetic, malformed literals and casts after a
syntactically divergent loop, plus a real uninitialized-read refusal.

## Evidence and reproduction

```sh
CARGO_BUILD_JOBS=2 cargo test --locked --manifest-path emitter/Cargo.toml --target-dir target/lint
CARGO_BUILD_JOBS=2 cargo clippy --locked --manifest-path emitter/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
CARGO_BUILD_JOBS=2 node tools/verify_llbc_unsigned.mjs /path/to/pinned/aeneas-bundle --require-wasm32 --output-dir target/llbc-unsigned-source
```

The Node orchestration harness freshly extracts `tools/llbc_unsigned_fixture.rs`,
uses the actual emitted target metadata, emits JS and declarations, and runs the
Core reference checker. It preserves full-width decimal observations before JSON
parsing. The separate handwritten Node assertion adapter and Rust native/Wasm
wrappers are validation tools, not compiler templates or interop implementations.
No Python tooling is added.

The completed local source run checked 820 aarch64-apple-darwin / 64-bit cases
against native host Rust, exact integer expectations, Core and emitted Node JS.
It separately checked 718 genuinely extracted wasm32-unknown-unknown / 32-bit
cases against Rust Wasm, exact expectations, Core and emitted JS. Record-result
controls use explicit scalar field wrappers for the Wasm ABI. These are not
native32 measurements. The harness runs target32 only when the pinned target is
already installed. Standalone diagnostic mode reports a missing target;
`--require-wasm32`, used by the complete repository gate, fails before builds
when the target is absent and never substitutes synthetic metadata. The toolchain
pin declares wasm32 and CI setup installs configured targets alongside every
existing component. It performs no timings or benchmark claims.

Six synthetic LLBC decoder/admission test groups cover explicit metadata,
width-tagged bounds, cast pairs, comparisons, declarations, dead unsupported
operations, no initializedness leakage and unchanged legacy admission. Existing
emitter tests and strict all-target clippy also passed. Runtime checks include
full-width values around 2^32/2^53/2^64, saved/cyclic values, hostile noncoercion,
canonical equality, SameValue zero and instrumented conversion ordering.

`proof/LlbcUnsigned.lean` supplies eleven small abstract laws for accepted target
sizes, typed literal bounds, exact values, casts/ranges/widening, canonical
equality and ordering duality. The completed local run rebuilt CoreScalar,
CoreUnsignedValues and this model in a fresh directory with pinned Lean 4.36,
warnings as errors and axiom ledgers. The new laws depend on no custom axioms,
`sorry` or native oracle; their ledgers contain only standard `propext` or none.

These model laws and behavioral comparisons do not prove the serde decoder,
actual source/TypeFacts/initializedness lowering, Charon-to-Rust correspondence,
native JavaScript arithmetic/conversion or Oxc printing. General frontend and
Rust-to-JavaScript preservation remain open. The complete gate also runs this model, source harness in required-wasm32 mode,
profile-specific TypeScript checks and a seventeenth browser document. That
source-backed document and Node share a small assertion adapter; generated source
modules and controls stay under `target/llbc-unsigned-source`, outside dist.
The completed local full gate passed all seventeen browser documents with pinned
Chrome 158, including actual freshly extracted host64/wasm32 unsigned modules,
followed by repository-wide Rust formatting and strict lint checks. All 22 dist
files matched the prior #58 SHA256 manifest exactly. All five generated proof
files matched their pre-gate hashes, with clean tracked/untracked proof checks.
The strict source stage repeated the separately attributed 820 host64 and 718
wasm32 cases above; these are behavioral case counts, not timing measurements.
