# Run-owned proof adapters

Current status: complete original-serial/build equivalence and the nine-run
Studio 1/2/4 cohort at exact850a3d3 passed; see [RESULTS.md](RESULTS.md).
Selected-policy use and unchanged full integration remain separate gates.
The optional downstream remainder adapter is unexecuted and has a known
outside-Lake context gap; it is not used for integration. Historical preparation
instructions below describe how the frozen build manifests are constructed.

Tracked `build.sh`, `verify.py`, proof/compiler/backend sources and all existing
drivers remain unchanged. Preparation requires exact baseline
`850a3d3eb9681aa7de832ca892950929e0070bf0`, a clean tracked tree and the original
build bytes at that commit. Source tree/revision/diff, every tracked input,
tooling snapshot, generated adapters and shim are hashed. Preparation copies
tracked sources into a fresh run-owned source root and symlinks the prepared npm
installation. All driver root/target/stage/TMPDIR outputs therefore stay inside
the run. No other worktree, shared compiler binary, product dist or proof output
is written.

## Exact command partition and independent reference

`prepare.mjs::splitBuild` fail-closes on unique source anchors. It preserves every
original explicit Lean command and its flags/budgets and extracts all eight
whole-suite calls exactly once. It generates:

1. `prepare`: the original first model/helper/binding checks plus Rust extraction,
   emission and Counter/Scanner Aeneas extraction. Serialized as before.
2. `common`: every remaining common model/counter/exporter/source/byte/kernel
   check and all three counter mutation/forgery drivers, in original order.
3. Eight independent whole-suite tasks: encoding, loop_state, loop_export,
   scalar_units (the complete verify_compilation_unit driver including all 26
   certificates and every nested helper), export_names, records, empty_records,
   llbc_loops. All depend on common; loop_export additionally waits for loop_state.
   Original mutation/control/restore chains remain inside their driver.
4. Publication waits for all eight suites. Only this barrier publishes copied
   app/dist and proof/generated inside the run-owned snapshot.

The pool has 11 tasks before optional downstream checks. It is intentionally
coarse: common application models/counters still run serially and remain part of
each run's invocation set and duration. This is not a three-certificate batch
slice or model-check deletion. The original flags are not globally replaced.

`mode: "original-serial"` generates a separate single-task adapter of the whole
original build, retaining all suite calls and their original ordering. Only
source/stage location, stage retention and the after-Lake PATH bridge change.
Initial preparation and the original-serial entry run outside Lake, preserving
the original separation of Rust/Charon from Lean LLVM loader variables. Only
the original later Lean block/common/suites enter the pinned Lake environment.
That bridge then reinstates the checked
Lean shim and existing LEAN_PATH, retaining the original bundle/backends/lean cwd; an outer-only shim cannot silently disappear
at the original nested Lake call.

The first real validation must be this independently traced original serial
build, alongside the unchanged authoritative gate on the selected implementation.
Only afterward compare a fresh pooled 1 build against that original reference.
Then compare 2/4 against the same reference. A candidate's own invocation set is
never used to manufacture its expected set. Passing all self-comparisons is
insufficient to establish original-build or full-gate equivalence.

## Strict dynamic invocation identity and evidence

The launcher resolves caller ancestry from actual Node/Python driver processes,
independent of scheduler task IDs. A top-level shell model compile has namespace
`build`; nested helpers retain their driver ancestry. IDs include namespace,
compile/runtime/kernel role, exact argv and source/include/import identities.
Duplicate identical calls retain multiplicity. These are observed dynamic
identities; no pre-run exact count is fabricated.

Every existing argv file and declared input is read before Lean starts. Literal
include_str paths resolve beside their Lean source. Direct import names resolve
against the actual LEAN_PATH plus declared pinned library roots; reviewed
Run/ExportAeneasScalar entrypoints additionally resolve their runtime-selected
source module. Unresolved imports invalidate the run before a failed import can
be mistaken for a negative proof. Direct imported .olean bytes remain opaque and
exact; the complete prepared dependency/tool manifest supplies the wider import
identity. Adjacent source files, when present, are additional identities.

All raw input hashes/bytes, argv, working directory, prefix declarations,
import hashes, outcome, signal, stdout/stderr hashes, axiom-ledger lines and
checking logs are retained. Volatile source/JSON/include bytes go into a
run-local content-addressed store before a driver can restore/delete them.
Generated certificates, tampered trees/bytes and byte-only controls therefore
remain inspectable after TemporaryDirectory cleanup.

Only format-aware allowlisted metadata may substitute declared absolute directory
prefixes: actual Lean Source-provenance comments and literal include_str paths,
original LLBC source-file metadata pointers, and known exporter batch IO path
slots. Exact span/JSON-pointer edits are retained. JS/Rust/program strings and
all include payload bytes stay RAW, even when payload filenames end in .lean or
.llbc; payload identity wins for dual-role files. Actual Lean CLI sources are
parsed separately from -o outputs and --run data arguments. Unclassified source
inputs fail closed. The only path values substituted are declared **absolute directory
prefixes**. Source/stage/run roots have fixed labels. Runtime temporary directory
roots beneath the task-owned TMPDIR are declared in a namespace-local registry
as first encountered, with every actual mapping retained. There are no AST,
operator, literal, theorem, branch, field, whitespace or semantic rewrites. Raw
hashes/bytes are kept alongside path-prefix-only comparison hashes. Opaque
compiled import mismatches fail for review; they are never normalized away.
If import metadata/path bytes prove nondeterministic, that is a validation
blocker to investigate before timing, not permission to ignore their hashes.

On non-runtime Lean failure, strict mode requires an actual checking-error
record. Runtime exporter/admission diagnostics and the original semantic
negative/no-output assertions stay intact. Resource exhaustion, missing or
incompatible imports, process failures/signals, timeouts or incomplete launcher
records make the entire run invalid even if an old parent accepts nonzero.
Atomic launcher slots and descendant draining remain enabled.

## Preparation interface

First produce a read-only identity manifest of the root-prepared pinned tools,
all applicable compiled import trees and relevant dynamic libraries. This scans
bytes only; it installs/builds/executes nothing:

```json
{
  "toolFiles": ["/STUDIO/PINNED/bin/lean", "/STUDIO/PINNED/bin/lake", "/STUDIO/BUNDLE/charon", "/STUDIO/BUNDLE/aeneas", "/STUDIO/PINNED/bin/rustc"],
  "importRoots": ["/STUDIO/PINNED/lib/lean", "/STUDIO/BUNDLE/backends/lean/.lake/build/lib/lean", "/STUDIO/OTHER/PREPARED/IMPORTS"],
  "facts": {"lean":"4.36.0", "rust":"nightly-2026-11-25", "aeneas":"nightly-2026.12.06-7d2dc39"}
}
```

```sh
node tools/proof-workers/fingerprint-prepared.mjs imports-config.json prepared-imports.json
```

Then use this configuration shape (all paths actual Studio paths, not these
placeholders):

```json
{
  "source":"/STUDIO/BASELINE850a3d3",
  "directory":"/STUDIO/NEW-RUN",
  "bundle":"/STUDIO/BUNDLE",
  "realLean":"/STUDIO/PINNED/bin/lean",
  "realLake":"/STUDIO/PINNED/bin/lake",
  "nodeModules":"/STUDIO/PREPARED/node_modules",
  "preparedImportManifest":"/STUDIO/prepared-imports.json",
  "mode":"pooled"
}
```

```sh
node tools/proof-workers/prepare.mjs run-config.json
```

Use a different fresh directory and `mode: "original-serial"` for the independent
reference. Source revision, import manifest and tooling bytes must match.
Preparation emits shell adapters and manifest only; it runs no proof/compiler.

After explicit root coordination, `run-prepared.mjs MANIFEST [WORKERS]` performs
identity preflight and executes the prepared manifest. **Do not run it merely
because preparation passed.** Preflight verifies source/tooling/shim/adapter
and every declared prepared tool/import hash; its duration is reported separately.
The initial run-owned preparation currently retains the original Cargo build/run
commands and uses fresh run-owned target directories. It does not silently
claim prebuilt compiler reuse: source-path/mtime changes can cause Cargo rebuilds.
Root must review a common third-party/compiler preparation or isolated target
seed policy before timing; no shared mutable target directory or installation
cache change is made here. Report this preparation separately and retain all
application model/exporter/kernel checks per run.

This IO warms those dependencies and must be part of the declared comparable
cache condition. Defaults to 1. Per-run report retains manifest, complete invocation
records, resources, results and publication root.

`compare.mjs REFERENCE_REPORT CANDIDATE_REPORT` requires original-serial reference
kind, passing complete runs, matching source/build/tooling/dependency identities,
the full invocation/outcome multiset, every candidate suite family and all
published/browser/loop fixture artifact identities. It retains raw artifact hashes
while comparing only declared run-prefix-normalized text hashes. Missing source
families, controls, duplicates, changed flags/inputs/imports/results or output
changes fail the comparison. Nothing sets `authoritativeFullGate` true.

`downstream: true`, plus chrome path/options, optionally generates a run-owned
copy of verify.py that skips only its already-completed build invocation. Cargo,
all downstream native/Core/JS/refusal/TypeScript and 16 browser checks remain.
This is an **equivalence candidate**, not the authoritative original gate.
Canonical cwd, expected failure category and complete printed axiom ledger are
also compared. Runtime IO.userError admission is accepted only for pinned
entry/caller/case diagnostics; unknown codegen/internal/initialization failures
are invalid, including non-runtime failures that also contain `error:`.

The original unchanged `tools/verify.py` full gate is still required on the
selected implementation before adoption.

## Remaining integration

The selected two-worker policy passed fresh use and unchanged tools/verify.py
outside Lake at850. The root-reviewed exact547b1b9 source specification then
passed fresh original-serial and selected-two-worker comparison (242 invocation
identities/outcomes,157 artifacts); its unchanged full18 gate passed exit0.
These547 checks are not part of the850 performance cohort. The optional downstream wrapper requires separate context
repair before use. No installation-cache changes were made.
