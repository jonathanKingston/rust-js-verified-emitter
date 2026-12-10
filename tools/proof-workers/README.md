# Proof-worker tooling and Studio evidence

[RESULTS.md](RESULTS.md) records the complete nine-run Studio cohort at exact
850a3d3: 231 identical Lean invocations and 147 matching artifacts per build.
Two/four worker wall times overlap; the selected **two-worker Studio policy**
uses fewer concurrent resources. The generic fallback remains 1. Fresh selected use and unchanged outside-Lake full16 integration passed at850
under frozen06. A clean2772-record fixed-guard post-audit is separate from the
fresh fixed-guard547 serial/equivalence passes (242 invocations,157 artifacts);
its unchanged full18 integration gate also passed exit0. Compiler semantics and the production gate are not modified here.

[INTEGRATION.md](INTEGRATION.md) describes the guarded original-serial reference,
run-owned adapters and independent complete comparison. [PLAN.md](PLAN.md)
contains the dependency/coverage/isolation design. The frozen measured source
archive and exact identities are recorded in RESULTS.md; later documentation or
source-spec updates are not silently substituted for measured bytes.

- `prepare.mjs` copies exact tracked sources and frozen tooling into fresh owned
  outputs. It verifies the approved revision/build and never executes proofs.
- `pool.mjs` schedules whole drivers with dependency barriers, locks, bounded
  checked Lean permits and descendant cleanup. Each mutation/control chain stays
  inside its driver. This is not arbitrary per-file parallel execution.
- `lean-launcher.mjs`, `identities.mjs` and `diagnostics.mjs` retain actual argv,
  cwd, raw inputs/includes/imports, logs, outcomes and axiom ledgers. Resource,
  internal, import, signal and incomplete-accounting failures invalidate the run
  even when a negative-test parent accepts nonzero. Large diagnostics are
  classified before tail truncation. Runtime admission is narrowly case-bound.
- `compare.mjs` requires a separately traced complete original serial reference.
  Exact identity/outcome multiplicities and every published artifact must match.
  Only reviewed provenance/IO metadata may replace declared directory prefixes;
  program literals and include payloads remain raw. Opaque import mismatches fail.
- `darwin-time.mjs`, `resources.mjs` and `host-cpu.mjs` record exact per-command
  Darwin CPU/maximum RSS, sampled descendant RSS, host CPU, pressure/swap and
  comm-only background evidence. Their distinct scopes are explained in RESULTS.
- `inventory.mjs` supplies a source census, not a replacement for observed dynamic
  invocation coverage. `schema.json` is the report design; raw prototype results
  are qualified only by separate complete comparison/resource review evidence.

Prepare manifests first; preparation is not authorization to launch a heavy job.
Within an authorized scheduled slot, explicit selected Studio use is:

```sh
node tools/proof-workers/run-prepared.mjs /ABSOLUTE/RUN/manifest.json 2
```

The selected policy is specific to the measured Studio/revision. The unchanged
`tools/verify.py` must still run outside Lake. The optional downstream remainder
adapter is unvalidated and has a known context gap; it is not used as that gate.
No installation-cache or exporter-reuse work is duplicated.

Light functional validation uses dummy processes, never real Lean performance:

```sh
node --test tools/proof-workers/*.test.mjs
```

The frozen measured version passed 53/53 tests, including shutdown/orphan cleanup,
stdout/stderr preservation, full-chunk diagnostics, lexical includes, raw payload
roles, semantic-literal forgery rejection, cwd, atomic bounds and logical input
ordering under random temporary directory permutations. Failed early real
instrumentation attempts remain separate auditable non-timing evidence.

## Published tooling versus admitted compiler sources

The CLI admits only exact pristine compiler revisions850a3d3 and547b1b9 with
their reviewed build hashes. A later commit containing these tools is not itself
an admitted compiler revision. Set `source` in the preparation config to a
separate pristine checkout of an admitted revision, then invoke
`node /TOOLING/tools/proof-workers/prepare.mjs /ABSOLUTE/config.json`.
Unknown or dirty compiler heads fail closed. The scheduler default remains1;
Studio-selected use explicitly supplies2. Compiler/default verification gates
are unchanged.

Functional tests likewise use a pristine source fixture rather than admitting
the tooling commit as compiler source:

```sh
PROOF_WORKERS_TEST_SOURCE=/ABSOLUTE/PRISTINE/547 node --test tools/proof-workers/*.test.mjs
```

The focused workflow checks Linux and macOS dummy/source behavior without
running Lean/Rust/Charon/browser jobs. Darwin-only accounting/collector tests
are skipped on Linux; Linux results are not Studio performance measurements.
The later main CoreScalarJs model and new source metadata/array/storage work
are outside the pinned source coverage. See [PORT-547.md](PORT-547.md) and
[evidence-summary.json](evidence-summary.json) for completed integration receipts.
