# Studio proof-worker results at 850a3d3

Nine complete measured proof-worker builds passed on the Studio (Mac17,14, Apple M5 Max,
18 cores, 128 GiB, macOS 27.0.1), using exact source
`850a3d3eb9681aa7de832ca892950929e0070bf0`, Lean 4.36.0 and the pinned
Rust/Charon/Aeneas toolchain. These results concern this source revision and
this scheduler. They are not Linux timings or timings for later compiler heads.

## Complete coverage and timing

Each run matched the independent original serial reference: all **231 Lean
invocations**, their multiplicities, argv/budgets, cwd, input/import identities,
expected outcomes and printed axiom ledgers, plus **147 published artifacts**.
All 2,079 measured invocations had complete per-command accounting. Every
positive, mutation, byte-only control, forgery and admission check remained;
whole driver native/Core/Oxc/legacy controls also remained enabled.

Balanced order was `[1,2,4], [2,4,1], [4,1,2]`. Installed dependencies and the
Cargo download cache were prepared/shared; every run used fresh owned Cargo
target directories and retained the original compilation commands. Thus these
are warm installed-dependency/OS-cache conditions with cold per-run compilation,
not reuse of a precompiled compiler target.

| Workers | Complete proof-worker build median (range), s | Proof/common+suites median, s | Prepare/extract median, s |
|---|---:|---:|---:|
| 1 | 808.988 (807.912–820.941) | 780.588 | 28.355 |
| 2 | 580.004 (579.122–580.311) | 551.453 | 28.520 |
| 4 | 580.067 (579.946–582.197) | 551.694 | 28.357 |

The complete proof-worker build includes preparation/extraction, common checks,
all suites and publication. It excludes the downstream original `tools/verify.py`
merge gate and its browser/native validation; no full-gate speedup was measured. Snapshot preparation (about 0.074 s) and input/tool preflight
(about 0.645 s) are reported separately. Monitoring overhead is included in
all configurations; no separate uninstrumented overhead estimate was measured.
Unmeasured compatibility/warmup runs are excluded from this table.

## Selected policy and resources

Select **2 workers** on this Studio: a 28.30% reduction in median complete proof-worker build
wall time and 29.35% in the proof/common+suites interval versus 1. Two and four
are within observed run noise; this is not a statistically proved point winner
over four. Two achieves the reliably faster tier with fewer concurrent resources.
The generic fallback remains 1; this does not select a policy for other hardware.

| Workers | Median sampled aggregate RSS peak, GiB | Median timed-slot maxima sum, GiB | Lean CPU core-equivalents | Mean host busy median |
|---|---:|---:|---:|---:|
| 1 | 9.705 | 8.970 | 0.992 | 8.00% |
| 2 | 9.987 | 14.560 | 1.428 | 10.71% |
| 4 | 18.491 | 25.718 | 1.452 | 11.01% |

Sampled aggregate peaks are lower bounds on the sum of descendant RSS, with
shared pages potentially counted repeatedly; they are not physical RAM usage.
The slot-maxima sum bounds only timed Lean processes, excluding untimed drivers.
Exact per-command Darwin user/sys CPU and maximum RSS, all raw time reports,
250 ms process samples, 1 s host CPU/pressure/swap samples and comm-only
background observations are retained.

All recorded swap remained zero; no resource, signal, missing-import or cleanup
failure occurred. The OS pressure-free metric reached 78% in r1-w1 and 74% in
r3-w4 (otherwise minima 93%). Minimum sampled unallocated free pages across the
cohort were 12.70 GiB; this differs from available/reclaimable memory. Existing
LMStudio activity/restart is visible in r1-w1/r3-w4. User processes were untouched,
and every sample is retained without outlier exclusion. The reserved window
excluded other compiler/proof jobs, not ordinary user/OS background work.

## Measured critical path

The observed dependency path is `prepare → common → loop_state → loop_export →
publish`. At 2 workers the median task durations are approximately 28.5, 279.7,
11.1, 259.9 and 0.86 s. In each two-worker run, total wall time is within 0.02 s
of the longest DAG path computed from that run's observed task durations.

The common task retains 80 Lean invocations; preparation retains 22. Loop-state
retains 7 and loop-export 26. The independent scalar-unit driver retains 64 and
fits within the loop-export interval, along with the shorter independent suites.
Four workers finish noncritical work earlier but leave this dependency chain.
They increase concurrent RSS and slightly increase several driver durations.

This is a property of this coarse scheduler and observed task durations, not a
proof that every individual Lean check is independently schedulable or that all
remaining work is inherently sequential. Imported models, shared setup and each
mutation/control/restore chain still impose barriers. Any finer partition needs
its own dependency/output-isolation audit and complete reference comparison.

## Integration status and reproducibility

Fresh selected-two-worker use in `selected-850-01` passed exact231/147
comparison, followed by unchanged `tools/verify.py` outside Lake: exit0, all16
browser documents and native/Core/Oxc/TypeScript/refusal controls passed. These
runs used frozen06 guards. A later guard review tightened final exit1 and fatal
diagnostics; a separate read-only post-audit passed all2772 traced records under
the fixed rules (1512 exit0,1260 exit1;5544 full-log hashes verified, no findings).
Old measured bytes/times/receipts remain untouched. Fresh fixed-guard547 original-serial and selected-two-worker builds have now
passed242 invocations and157 artifacts; its unchanged full18 integration gate
also passed exit0 on2026-12-10. The post-audit is separate from those fresh executions. The optional
`downstream:true` remainder adapter is unvalidated and is not used: it currently
enters Lake where original verify.py must start outside it.

A subsequent source-spec update is separately pinned to fully verified
`547b1b9384b70e769ebfe3c2b4043f7696a3184d`, with fresh serial equivalence passed and
selected-policy full18 integration passed. Its results must not be pooled here.
Arrays/storage/other unfinished work is excluded.

Measured tooling is frozen in `proof-workers-pretrace-06.tar.gz`, SHA256
`589d5d92b5aa1ae89e067360d64d3f3e040df6dcadea448b2f77d5f6db5a8442`.
Source-tree identity is
`ac4e88fc721ca01ef24a34bc10e854658e9aa3a3c91ad8a6bddf42588b75411c`;
prepared tool/import identity is
`544f5b6d017711b1fe5b49ec91c18859d8017590b18b54fbafc33bfb4d3859f9`.
The accepted pair is `serial-audit-06` / `pool-equivalence-04`. Invalid early
instrumentation runs and the prior order-only diagnostic are retained separately.
All source, raw argv, logs, volatile input blobs, artifact blobs and exact hashes
remain auditable. The later fixed-guard dummy/source regressions passed 67/67; their times
are not proof-performance evidence.

This changes scheduling/tooling only. It does not strengthen the compiler's
semantic preservation claims or turn behavioral conformance into completed
Rust-to-JavaScript verification.
