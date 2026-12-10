# Compiled exporter reuse integration — preparation only

Base: published product integration #80, commit
`90660e312d84a71537f21efb607bcf7b4b2d5f8a`. This ports only unique #55 commit
`a5680a26813ea3585d47927a60734980c14076f4`; it does not merge its old #52/#54
ancestors or create another reuse implementation. Inherited #77/#79 tooling,
AST/profile contracts and #80 product/nominal contracts remain intact.

Each fresh build compiles ExportAeneasScalar once, then calls RunAeneasScalar.
A bounded same-module batch imports only an immutable source Environment once.
Every request still enters exportOne/exportClosed with fresh Reader, State,
Meta/Core context and nominal/layout state. Source files, theorem generation,
proof budgets and every separate kernel/source/exact-byte/forgery/refusal check
remain. The direct source path is retained for source/compiled-single/batch byte
comparison. No proof result or compiled exporter is restored across builds.

The original3 signature and26 sequencing requests keep their separate output
pairs and individual kernel checks. The new reuse control requires all three
report entries (valid, refused, valid), normal OS exit0 with empty streams,
explicit logical request codes, exact refusal identity and paired output
absence. Logical request exit_code1 is never converted into an OS exit1.
Malformed, empty, oversized and cross-module batches have exact observed
process diagnostics and fresh paired sentinels. I/O failures are not
transactional; failed entries are never consumed as successful outputs.

The early registered-nominal invariant precedes primitive/Prod normalization.
The product400 cohort, explicit49/48 completion inventories, codec/step laws,
public-product refusal, nominal-alias controls, typed source contracts and all
strict Python refusal helpers remain. All callers, including the new alias CI
driver, use the compiled wrapper. Existing #77 timing/cache code is preserved.

## Historical and current evidence

`tools/fixtures/pr55-reuse-refusals.json` is byte-unchanged historical850/55
process/report evidence. Its legacy currentExporterHash/fresh55 labels still
refer to those historical sources. Frozen text under pr55-history is bound to
actual git-show a568 source and the exact prepared guard patch
`c23e301a7428aca14e16b58367935c32f01eadd61db4dd43755e1daf13b8900e`.
The historical guard snapshot is not the newly adapted guard. No historical
hash has been relabelled as current. Fresh current source/module/driver/model
bindings and actual process evidence must be recorded separately after a lease.

Lightweight validation:67 Node tests and12 validation-tooling tests passed;
JavaScript/Python/shell syntax passed. A source reversal audit restores the
exporter byte-exactly to #80 after removing only #55 Environment plumbing,
showing generated proof strings and reifier/type behavior are unchanged. Python
AST checks preserve all four strict helper bodies, all10 negative callsites and
all8 syntactic individual kernel-call expressions (loops still check every
request;8 is not the number of runtime proofs).

No Cargo, Lean, Rust/Charon/Aeneas extraction, Studio, browser, full gate or
benchmark was run for this preparation. No current byte-equivalence, kernel
acceptance or speedup is claimed. The central mandatory positive guard is reused;
closed positives require their final JSON ledger, while current single-root
certificates emit source_eq after json_matches. The separate completion work
owns any stronger common claim API and proof-ledger changes.

Before adoption, schedule a fresh compiled exporter/model build, current
source/compiled-single/batch exact-byte parity, complete positive/negative
kernel and batch isolation controls, product400/49/48 plus all retained bridge
and refusal checks, then the unchanged complete gate on the final combined
head. This setup change does not establish general extraction, TypeFact/heap,
native-JavaScript/Oxc or minifier preservation.
