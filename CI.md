# Reproducible verification

`.github/workflows/verify.yml` runs the entire existing suite on pull requests to
`main`, pushes to `main`, and manual dispatch. It starts from a clean Ubuntu 24.04
x86-64 checkout without pre-generated `dist/` files. CI caches dependency downloads,
not compiler build outputs or successful verification results.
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
- The isolated Oxc wrapper tests construct ASTs, generate and reparse modules,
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
- Checked scalar exports compared with BigInt over 49 operand pairs.
- Native Rust versus emitted JavaScript over 30 transitions per entry point and
  JavaScript scalar-input rejection.
- TypeScript checking of generated declarations.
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


## Fast development feedback and timings

`tools/verify.py` remains the complete verification entry point, with all existing
checks enabled. CI still runs strict lints, the complete suite and generated-proof
reproducibility. Focused commands are development checks, not merge approval.

```sh
# No Aeneas bundle or browser required:
python3 tools/validate.py rust                 # all four compiler crate suites
python3 tools/validate.py rust --crate ast     # restricted builders / Oxc
python3 tools/validate.py rust --crate core    # validator / interpreter
python3 tools/validate.py rust --crate js      # Core-to-Oxc lowering
python3 tools/validate.py rust --crate emitter
python3 tools/validate.py lean-models          # eight fresh Core/model checks

# Each integration command first runs the existing full build, including proofs.
# This is deliberately slower than unit checks: there is no stale-build bypass.
python3 tools/validate.py build --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py records --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py calls --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py branching --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py scanner --aeneas-dir "$AENEAS_DIR"

# Unchanged full gate, with optional machine-readable diagnostic timings:
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" \
  --timings-json target/validation-timings.json
python3 -m unittest discover -s tools -p test_validation_tooling.py -v
```

`lean-models` compiles CoreScalar, CoreInitialization, CoreRecords,
CoreRecordPaths, CoreCalls, CoreControl, ScalarCallLinking and CoreAddJs in
order into a fresh temporary directory. It does not check Aeneas source/byte
certificates, extraction or browsers. Each focused success explicitly identifies
itself as not the full merge gate. Focused checks write only in their own checkout
and temporary directories; do not run them concurrently with another build in the
same checkout.

Both entry points print monotonic wall-clock timings and accept `--timings-json`.
The JSON schema is `{ "schema": 1, "records": [{ "name": "…", "seconds": 0.0,
"status": "passed" }] }`. Failures and interrupts record `failed` and propagate;
the report is written in a `finally` block (a forced process kill cannot write it).
Records can overlap: full-suite, integration and command records are nested and
must not be summed. `build.sh` additionally prints three phase durations to stderr
for core models/runtime, extraction/JavaScript and source certificates/fixtures.
These shell durations remain in the log, not as separate JSON records. CI uploads
the JSON report beside the verification log even when verification fails.
Timings describe validation overhead, not generated-program performance.

## Dependency cache boundaries

- setup-node caches npm's package-download store keyed by `package-lock.json`;
  `npm ci --include=dev` still runs and verifies package integrity.
- Cargo caches registry indexes, package archives and Git object databases. The
  exact key includes runner OS/architecture, all Cargo lockfiles and the Rust pin.
  No broad fallback keys or target directories are restored; locked builds/tests
  and Clippy still run.
- The pinned toolchain archive cache includes runner OS/architecture and the setup
  script/Rust/Lean pins. `setup_ci.sh` checks every restored archive against its
  hardcoded SHA-256 before extraction. Missing/corrupt entries are downloaded to a
  partial file, verified and renamed only on success. Every run unpacks afresh and
  installs/checks the pinned tools. Rust/Lean installations and prepared Mathlib
  build outputs are not cached by this change.
- `dist/`, generated proof artifacts, local `.olean` files and test outcomes are
  never restored from these caches. A cache hit does not skip any merge check.

Cold/warm CI savings have not been benchmarked. The phase measurements should guide
any later incremental Lean build or bounded parallelism work.

## Certificate profiling and compositional scalar byte checks

The source-certificate/fixture phase now times each top-level Lean check and
fixture script. `verify_compilation_unit.py` also times individual extraction,
export, source/byte checks and expected refusals. To retain subprocess timings:

```sh
export VALIDATION_PROFILE_JSONL="$PWD/target/certificate-timings.jsonl"
mkdir -p target
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" \
  --timings-json target/validation-timings.json
```

The JSONL file appends schema-1 objects with `pid`, `name`, `seconds` and `status`.
Use a fresh destination for each run. Parent checks include child time; records
must not be added together. CI uploads this file alongside the existing reports.
The command wrapper inherits streams, executes an argument vector directly, and
preserves nonzero exit codes and child signal identity. Expected-refusal records
report whether the refusal assertion passed; they do not turn failed positive
proofs into successful checks.

The completed PR #48 Linux baseline (run 48307060756, commit 4fdb369) measured
4043.29 seconds for full verification, including 3924.67 seconds in the
source-certificate/fixture phase. Timestamped output contains two approximately
1173- and 1044-second gaps around the closed-call scalar fixture and its negative
checks; these gaps include multiple operations, not isolated command timings.

Closed-call scalar documents previously used `rfl` on the complete JSON encoder,
although record documents already had compositional byte witnesses. They now use
the same existing kernel-checked encoder laws and character-list tactics. The
`documentWithRecords ... = include_str ...` proposition, source-body/callee
statements and proof scripts are unchanged. JSON output is unchanged. All existing
positive proofs, mutations and forged-certificate checks remain. An additional
coherent argument-order mutation must first pass byte-only checking and then
produce a genuine Lean source-checking error; resource exhaustion is not accepted.
Closed-call checks use the same single-worker/4-GB limits as record certificates.

This changes proof construction, not the functional evaluator or compiler
semantics. It introduces no theorem axioms, `sorry`, hash replacement, native
oracle, proof-result cache or skipped check. It does not complete general compiler
verification. The scalar single-function certificate path and tracked counter
proof artifacts are retained. Hosted before/after timings and run identities are
recorded in the follow-up PR; local timings are separate observations and are not
pooled with Linux measurements.

## Reusing exporter setup without reusing proof results

`build.sh` compiles `ExportAeneasScalar.lean` once into its fresh staging directory.
`RunAeneasScalar.lean` imports that module and runs its existing entry point. No
compiled exporter is restored from a cross-build cache. The direct source entry
point remains available for regression comparisons.

The three basic signature exports and 26 scalar conformance exports use two
bounded batches. A batch imports one source module once, then runs the existing
export logic with fresh per-request reification state. Its JSON request file is
an array of ordinary exporter argument lists; every list must name the same
module. Empty, malformed, cross-module and >256-request batches refuse. The
report contains one `exit_code` and `error` per request; the harness requires every
positive result to succeed and checks the report length. Requests are processed
in order, and a refused request does not suppress subsequent requests.

Each original JSON/certificate file is still generated separately. Each original
source/byte certificate is still kernel-checked in its own Lean process; every
existing mutation/refusal/native/browser check remains. The additional exporter
regression compares source, compiled-single and batch output bytes, checks the
positive certificates independently, exercises a failed request between valid
ones, and rejects invalid batch manifests. This reuses an immutable source
module environment within one process, not proof success or mutable compiler
state across builds. No proof statement, evaluator or compiler admission rule is
changed by this optimization.

## Installation work still repeated

The configured caches hold npm downloads, Cargo downloads and the pinned
Aeneas/Elan/Chromium archives. They do not hold installed Rust/Lean toolchains,
Ubuntu packages, extracted toolchains, `node_modules`, Cargo build directories,
or prepared Mathlib/Aeneas build outputs. Setup still verifies/unpacks archives,
runs rustup/Elan, runs `npm ci`, and prepares the pinned Mathlib dependencies.
Mathlib's own download store (`~/.cache/mathlib`, overridable with
`MATHLIB_CACHE_DIR`/`XDG_CACHE_HOME`) is also not in the workflow cache list.

The recent stacked-branch manual runs reported cache misses even for configured
stores: GitHub cache scope does not let a new branch restore caches saved only
on a sibling research branch. Warming matching keys on the default branch after
the tooling changes land is a separate improvement from adding cache coverage.
Node/Python setup also uses the runner's tool cache through the pinned setup
actions. Installation-cache changes are deliberately separate from the exporter
comparison; proof objects/results remain outside the workflow caches.
