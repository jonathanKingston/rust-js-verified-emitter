# Reproducible verification

`.github/workflows/verify.yml` runs the entire existing suite on pull requests to
`main`, pushes to `main`, and manual dispatch. It starts from a clean Ubuntu 24.04
x86-64 checkout without dependency/build caches or pre-generated `dist/` files.
The workflow uses read-only repository permissions and immutable action SHAs.

Charon LLBC feeds the Rust ES-module emitter and Aeneas Lean model generation.
An explicit opt-in counter scalar kernel additionally passes through validated
Core IR and restricted Oxc builders; default output remains unchanged.

## Pinned inputs

| Input | Pin |
| --- | --- |
| Rust and components | `rust-toolchain.toml`: `nightly-2026-11-25` |
| Charon and Aeneas | `nightly-2026.12.06-7d2dc39` release bundle; versions checked by `tools/build.sh` |
| Lean | `lean-toolchain`: `leanprover/lean4:v4.36.0` |
| Lean dependencies | The release bundle's `lake-manifest.json` revisions and matching Mathlib cache |
| Elan installer | `v4.5.0` |
| Oxc wrapper | `=0.162.0`; separate `crates/js-tooling/Cargo.lock` |
| Node / Python | `24.22.1` / `3.12.12` |
| TypeScript and npm formatter | `package-lock.json`, installed with `npm ci --include=dev` |
| Chromium | Chrome for Testing headless shell `131.0.6778.85`, Linux x86-64 |

`tools/setup_ci.sh` verifies SHA-256 digests before unpacking the Aeneas, Elan, and
Chromium archives. Updating a release requires reviewing its version and digest.
The Ubuntu runner image, system libraries, rustup bootstrap supplied by the runner,
and remote package services remain environmental dependencies: this is a pinned,
repeatable verification recipe, not a hermetic or bit-reproducible OS image.

## Checks retained

- The pinned `rustfmt` and Clippy check the counter crate, emitter, both browser
  crates, the isolated Oxc/Core IR/JS backend crates, and the standalone host and
  scanner. Clippy treats warnings as errors
  and rejects debug macros, unfinished implementations, and undocumented
  unsafe blocks.
- The isolated Oxc wrapper requires printed modules to reparse to the same AST,
  ignoring source locations and redundant parentheses. Tests construct ASTs,
  inspect scope resolution, reject syntax errors, and independently check/execute
  generated JavaScript in Node. The opt-in scalar path uses Oxc through the same restricted builders.
- The scalar Core IR tests cover validation, exhaustive byte arithmetic, full-width
  integer/cast boundaries and ordered branch/block execution. Initial Lean scalar
  range/error/cast models are checked with warnings as errors; they do not verify
  the Rust validator or interpreter.
- The isolated checked-u32-add JS backend is compared with the Core interpreter,
  native Rust and a BigInt oracle in Node. Its AST-built helper and abstract
  straight-line lowering models are checked separately in Lean; the concrete
  Rust/Oxc/native-JS correspondence remains unproved.
- Lean scalar lowering/printing proofs and Aeneas counter bounds proofs.
- Exact counter JavaScript translation certificate, including its bounds corollary,
  18 mutation rejections, and a forged-certificate rejection.
- The opt-in Core counter artifact receives a separate exact-byte Lean certificate
  for both exports and bounds, with 17 parser/kernel mutation checks; fresh renamed
  LLBC/native/Core/Node parity, full-width counter comparisons, refusal regressions
  and a functional Chromium document exercise the path.
- A generated scalar corpus compares native Rust, the Core interpreter and five
  JavaScript output modes. Lean checks generic scalar block/function lowering in
  the abstract semantics, including instruction order and branch transfers.
- Checked scalar exports compared with BigInt over 49 operand pairs.
- Native Rust versus emitted JavaScript over 30 transitions per entry point and
  JavaScript scalar-input rejection.
- TypeScript checking of generated declarations.
- Todo model regressions against native Rust for the shipped module and all four
  combinations of readable and compact locals (with owned collections enabled).
  All four add-only runtime combinations must explicitly refuse Todo's non-add
  scalar operations. Each admitted profile also runs four fixed seeds
  of 600 actions against an independent JavaScript behavior model, checking every
  return value, filtered view, saved snapshot and detached copy after each action.
- Chromium TodoMVC editing, routing, reload/persistence recovery, single and bulk
  actions (including empty filtered views), later event-loop callbacks and DOM
  listener cleanup.
- Unsupported Rust remainder rejected by the emitter.
- A real Chromium DOM, npm formatter import, both counter bounds, explicit and
  bounds-check panic paths, and counter clicks after the next event-loop turn.
- A clean Git diff for regenerated, tracked proof artifacts.

CI fails on any stage failure. The suite's output is retained as an Actions
artifact, including on verification failure. Dependency-install failures remain
visible in the corresponding Actions step logs.

Run `bash tools/lint_rust.sh` by itself for the Rust checks. The browser and
scanner use item-level lint expectations when the suggested Rust lowers to a
shape outside the supported LLBC subset. The gate reports stale expectations
as errors. The verification suite separately exercises the intentionally
unsupported Rust fixtures and checks the generated bindings and proof artifacts.

## Reproduce on Linux x86-64

From a clean checkout, install Node and Python at the versions above, rustup, and
the Ubuntu system libraries listed in the workflow. Then:

```sh
bash tools/setup_ci.sh /path/to/empty-toolchain-folder
source /path/to/empty-toolchain-folder/env.sh
bash tools/lint_rust.sh
npm ci --include=dev
python3 tools/prepare_proof.py "$AENEAS_DIR"
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" --chrome-no-sandbox
git diff --exit-code -- proof/generated
```

The headless browser uses `--no-sandbox` in the isolated CI job; the suite's
ordinary local browser invocation can retain the browser sandbox.

The default compiler subset retains the assumptions documented in `README.md`,
`EMISSION-PROOF.md`, and `TRANSLATION-VALIDATION.md`. The opt-in scalar subset,
artifact-specific certificates and outstanding general/native-JavaScript proof
obligations are documented in `emitter/SCALAR-CORE.md`. The fixed helper bytes are
interpreted using mathematical primitive contracts, not proved ECMAScript semantics.


PR 6 also runs complete scalar units from both frontends, fresh renamed Rust →
Aeneas fixtures with varied signatures, exact functional-source/JSON certificates,
and the whole Oxc counter artifact certificate and mutation checks. A separate
Chromium document loads both units and TypeScript checks both declarations.
See `emitter/SHARED-UNITS.md` for the precise admission and open proof obligations.
