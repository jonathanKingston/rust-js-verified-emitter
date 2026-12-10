# Studio 1/2/4 proof-worker experiment

This document preserves the initial design-stage status and constraints. See
[RESULTS.md](RESULTS.md) and [PORT-547.md](PORT-547.md) for subsequently executed
measurements and integration results; the historical future-tense statements
below are not the current run status.

Initial status: design and scheduler/collector prototype at source baseline
`850a3d3eb9681aa7de832ca892950929e0070bf0`. No proof performance measurement,
production gate equivalence or worker-count recommendation has been established. Accessible local hardware is not the requested Studio; do not
use MacBook measurements as Studio evidence. At design start Studio access was pending. Root subsequently confirmed its
connection and hardware; root owns dependency setup and scheduling. Actual
prepared environment identity and a coordinated slot remain required before
measurement. No additional discovery/SSH probe is needed
until the user supplies connection information.

## Experiment and acceptance

Use one dependency-aware build and an upper bound of 1, 2 or 4 active proof
processes, not 1/2/4 redundant complete builds. Preserve every applicable positive
model/source/body/codec/byte/kernel check, mutation, coherent-forgery byte-only
control, actual-source rejection, metadata/export refusal and downstream
native/Core/JS/TypeScript/browser check. Existing `tools/verify.py` is authoritative:
Cargo tests, build.sh, scalar/host/Todo checks, fresh conformance and all **16**
browser documents remain required. A proof-only pool timing is not a full gate.
The prototype does not yet run or certify this complete inventory.

Record the exact repository revision/tree status and hashes of proof/driver/Rust
inputs, lockfiles, toolchain files, Lean/rustc/Charon/Aeneas/compiler binaries and
imported dependency identities. Do not silently incorporate another research
branch. Pin all per-command argv, Lean flags, heartbeat/recursion/memory/timeout
budgets and checking modes identically across worker settings. Existing defaults
vary by command: preserve those differences between commands. Adding global
`-j1`/`-M4096` to previously different commands is a separate reviewed baseline
change, not an unreported pool optimization. No custom axioms, sorry, native
proof oracle, relaxed theorem or removed negative control is permitted.

Prepare installed toolchains, third-party imports and a fixed compiler binary
once for the cohort; report prepare time, bytes and hashes separately. Each
measured run still performs every application model/counter/source/certificate
compile/check required by the original gate, including its exporter-module
compilation. Dependencies are shared inside that run after their checked tasks
finish; setup reuse must not remove model IDs from the 1/2/4 coverage multisets. Setup reuse #55 and upstream
#48/#51/#52 are already incorporated work, not new worker-pool gains. Keep cache
installation changes outside this experiment. Each measured run gets a fresh
run directory and output namespaces; materialize the same prepared inputs for
all settings. Distinguish warm source/OS/dependency conditions from cold output
conditions. Do not purge system caches or restart the Studio without explicit
coordination. A fresh output directory is not a claim of cold OS cache.

If feasible use at least three balanced warm repetitions per setting, with
predeclared order such as 1,2,4 / 4,1,2 / 2,4,1. Run settings serially, not competing
against each other. Retain all raw samples and invalid runs; report medians and
spread for comparable runs only. Record separate preparation, pooled proof and
complete-gate wall times. Never add pooled duration to a separately rerun full
gate and call that the same pipeline speedup. Integration must prove unchanged
check-identity multisets and artifact hashes against the serial reference.
Choose the fastest reliably measured setting with memory headroom and stable
pressure/swap, not the setting with the most workers. If those conditions are not
met, report uncertainty or stop instead of declaring a winner.

## Source-backed dependency and mutation inventory

`inventory.json` is a hashed source/import census, not an observed dynamic check
count. Every `lean` invocation must eventually receive a stable logical check ID
(e.g. family/case/positive-or-forgery), exact source/byte inputs and result. A
command count alone cannot establish complete coverage. Compare multisets of
IDs, expected outcomes, argv/flags and identities for each 1/2/4 run; a missing,
extra or mismatched check invalidates a comparison. Batched export generation
must keep separate certificate/kernel checks; never replace them with a batch
success count. Counts here are audited families, not fabricated kernel totals.

| Driver or phase | Required retained checks and output/dependency rule |
| --- | --- |
| `build.sh` first proof phase | CoreScalar→UnsignedValues/Calls→Control/CallLinking/AddJs; CoreRecords→RecordPaths; independent CoreInitialization. ScalarEmitter→LlbcCheckedAdd; independent ScalarBranching; both→ScalarEmitMain. BrowserPlatform→BrowserBoundary. Compile full import DAG, not lexical filename order. Retain helper binding diffs and mapping mutations. |
| `test_checked_add_mapping.py`, `test_option_mapping.py` | Changed checked-add helper and Some→None mapping must report intended Lean checking diagnostics. Current nonzero/error tests need resource classification, not removal. |
| `build.sh` extraction/emission | Serial prepared Rust/Cargo/Charon setup; counter/host/scanner/Todo/DOM extraction, native fixtures, generated runtimes, Core cycle/unsigned32/unsigned64 examples. Retain all outputs and DOM signature checks. Never publish a partial app/dist. |
| Counter/Scanner model lane | Counter→Bounded→CounterValidation→ScalarCounterSyntax→CoreCounterValidation/AeneasCounterValidation; Scanner→ScannerBounds independent. Keep each validator generation followed by exact generated-certificate kernel check. |
| `test_validation.py` | 18 original counter mutations plus separate forged kernel certificate; driver diagnostic and no-output assertions retained. |
| `test_core_counter_validation.py`, `test_aeneas_counter_validation.py` | 17 mutations each plus each independent forged certificate; do not count resource/timeout/signal as refusal. |
| Aeneas model lane | AeneasScalar→Encoding/Calls; LoopState→LoopResult; Calls+LoopResult→FunctionalLoops; ScalarTactics+Calls+Nominal→ExportAeneasScalar; RunAeneasScalar imports compiled exporter. Preserve actual import DAG and original compile flags. |
| `aeneas_encoding.mjs` | Large concatenation and Unicode/escaping/NUL positives; changed-byte and changed-whitespace negatives. Owns stage/encoding-tests. |
| `aeneas_loop_state.mjs` | Fresh Rust/Charon/Aeneas source, source-state and result-codec positives, two state and two result/decoder forgeries. Owns root/target/aeneas-loop-proof. |
| `aeneas_loop_export.mjs` | Depends on loop_state output plus FunctionalLoops/exporter. Whole-source/exact-byte certificate, changed bytes, simultaneous-swap/deleted-check coherent forgeries, wrong-tag decoder, public-product refusal, predicates/And→Or coherent forgery. Byte-only controls must pass before source rejection. Retain 24 declarations, all 400 native/Core/Oxc/legacy cases and boundary/stack/TS checks. Owns root/target/aeneas-loop-export. |
| `verify_compilation_unit.py` | Counter tampered byte/source claims; generic fixture/hygiene positives and refusal cases; **all 26** sequencing source certificates plus private Unit-argument source certificate; dropped-unused-check rejection; closed-call source/link/bytes and mutations; backend/native/legacy/TS checks. Private TemporaryDirectories and LEAN_PATH module names must stay isolated. Internal mutation chains stay serial initially. |
| `exporter_reuse.mjs` | Invoked inside scalar and loop suites. Batch/single/source outputs equal, separate kernel checks retained, middle failure recovery, all four malformed/empty/oversized/cross-module batches refuse before writes. No global deduplication of these checks. |
| `closed_call_certificate.mjs` | Invoked by verify_compilation_unit; coherent bytes-only control precedes actual-source argument-order forgery rejection; restore original bytes in finally. |
| `aeneas_records.mjs` | Fresh record extraction, source/callee/layout/bytes checks; label-byte mismatch; coherent projection forgery with positive byte-only control; erased/foreign-record refusals; public-record input refusals; all 48 cases/TS. Owns target/browser-fixtures/aeneas-records. |
| `empty_records.mjs` | Actual source/byte/nominal checks; wrong-tag byte-only and source rejection; **12 metadata mutations**; true Unit no-hints positive; all 29 native/Core/Oxc/legacy cases/TS. Owns target/browser-fixtures/empty-records. |
| `llbc_loops.mjs` | All 252 bounded native cases, 100000/100001 loop controls, divergent StepLimit and seven mutated-input refusals. Owns stage/loops* plus target/browser-fixtures/llbc-loops. Not itself a Lean driver; retain as integration lane. |
| `export_names.mjs` | Both frontends, reserved aliases, eight invalid names, boundary/signed-zero and TS checks. Owns target/browser-fixtures/export-names. |
| `verify_scalar_core.py`, `verify.py` | Remaining scalar/call/native/refusal/record/DOM/scanner checks and all16 browser pages run after published artifacts/fixtures. `verify.py` invokes build.sh; avoid accidentally running it concurrently with pooled build. |
| `lean_rejection*.mjs`, `aeneas_certificate*.mjs` | Unit tests and helpers are coverage dependencies. Preserve resource rejection rules and coherent witness repair. |
| `prepare_proof.py`, `setup_ci.sh`, workflow | Environment/dependency/toolchain setup, not pooled proofs. Keep installed/cache work unchanged; prepare externally once. Existing CI full verification and generated-proof reproducibility remain mandatory. |

Initial task granularity is a model compile or a **whole synchronous driver**.
Those drivers normally issue one Lean process at a time; inspect descendant
processes to enforce that assumption. A finer pool for the 26 independent scalar
certificates is possible only after generation has completed and each certificate
has an immutable own output. Retain source batch generation once; do not rerun
exporter/setup once per worker. Do not parallelize mutation/restore steps sharing
a certificate, JSON or metadata file. The two model proof adapters in loop_state
share a directory but use distinct files; retain driver serial semantics first.

## Isolation and barriers

Each run owns its stage, generated proofs, compiler outputs, TMPDIR and fixture
root. Common prepared imports are read-only; topologically compiled run-local
models become read-only inputs after completion. Preserve LEAN_PATH precedence:
fixture's Counter/Records/LoopProofSource modules ahead of stage/common deps.
`Counter` is reused as a module name in distinct temporary suites and must never
share an output directory. No simultaneous writes to the same .olean/.ilean,
certificate/JSON, native binary, target dir, dist or proof/generated path.

Current drivers hardcode root/target directories and build.sh finally publishes
to app/dist and proof/generated. Prepared adapters now use an isolated run root; see INTEGRATION.md. The main
tracked build.sh/verify.py are unchanged. Complete original-serial/build
equivalence at850 is now established; selected-policy full integration remains
separate. See RESULTS.md for the actual measured cohort.
Within one isolated run root, distinct listed driver directories permit coarse
lanes, but shared stage filenames and publication still require declared locks.
One suite instance per run; no simultaneous complete 1/2/4 runs. Gather artifacts
and compare hashes only after all applicable tasks pass; publish once at a final
barrier. Browser/full gate follows complete fixture publication. A comparison
must include the same driver and kernel check identities regardless of topology.

## Resource collection and checked Lean launcher

Monitor each worker and all descendants (driver→Lean, not just Node/Python RSS).
Sample PID/PPID/RSS/cumulative CPU at a common interval, union descendant PIDs
before aggregation, retain per-process peaks and aggregate sampled peak. `ps`
samples can miss short-lived peaks and CPU from exited children; label them as
lower bounds, not exact maxima or CPU utilization. For actual Studio runs add
Darwin `/usr/bin/time -l` per actual Lean command (including user/system CPU and
max RSS) and task accounting, and reconcile against samples. Record sampler
interval, missed samples, overhead and PID identity/reuse assumptions. Sample
`vm_stat`, `memory_pressure -Q` and `sysctl vm.swapusage` at common boundaries and
intervals, preserving raw values/page size. Compute pressure/swap/pageout deltas;
never subtract unrelated absolute counters as if they belonged to one worker.
Capture actual host specs/workload before/after; stop/mark invalid if unplanned
heavy competing work or memory distress makes cohorts incomparable.

`lean-launcher.mjs` is a prototype PATH shim target. Prepend the shim **after**
`lake env` has established its environment, first saving the resolved absolute
pinned real Lean path and retaining the established LEAN_PATH. Prepending only
outside lake env is insufficient because Lake may replace PATH. Atomic run-owned
launcher slots bound actual spawned Lean processes even if a driver accidentally
launches multiple children; a killed launcher leaves an incomplete record that
invalidates the run rather than releasing a possibly live process slot. It keeps exact underlying
Lean argv, streams stdout/stderr, records start/end, status/signal and resource/
infrastructure diagnostics, and writes a sticky invalid marker. Thus a parent
negative harness swallowing nonzero cannot make an OOM run valid. Signal,
spawn failure, incomplete start/end record, timeout, memory/heartbeat/recursion/
stack exhaustion or missing imports invalidate the entire run. An alert is
logged and new tasks stop; drain/terminate active process groups before retry.
A genuine negative must additionally match its stable expected checking or
admission diagnostic and no-output policy. A positive byte-only control is never
allowed to fail. Helpers currently guard some negatives, not all; the launcher
supplements them and does not replace semantic negative assertions.

Run-owned adapters, strict dynamic identities and independent original-serial
comparison are described in [INTEGRATION.md](INTEGRATION.md). Complete real
build equivalence, Darwin accounting and nine measured Studio runs passed at850;
see [RESULTS.md](RESULTS.md). The unchanged full gate is a separate requirement.
Its dummy tests demonstrate
pool ordering/locks, failure propagation and swallowed-resource invalidation;
they provide **no proof performance evidence**. Real runs require reviewed
integration/coverage validation plus actual Studio access and root scheduling.

## Data schema and report

Use `schema.json` for run metadata and event categories; prototype result fields
are a subset explicitly marked prototype. Store configuration (workers, hashes,
cache condition, repeat/order, task DAG, argv/flags), preparation/pool/full times,
per-check identity/outcome, exact diagnostic logs, artifact hash comparison,
per-command time records, sampled process trees, host pressure/swap before/during/
after, invalidation reason, and final gate result. Preserve invalid cohorts.
A report groups each cohort by exact identity and condition; show medians/spread,
peak memory/headroom, CPU utilization from complete accounting, and pressure/swap
deltas. If data are incomplete, explicitly mark unknown; do not select a setting.
