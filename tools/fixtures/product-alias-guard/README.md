# Registered alias ordering controls — unexecuted

These are handwritten Lean definitions paired with synthetic metadata mutations,
not extracted Rust and not native conformance observations. The synthetic source
claims four local nongeneric empty structs. The Lean pair deliberately aliases
three registered identities to U32, Bool and Prod, while GoodUnit is a valid
registered Unit alias. OrdinaryProduct is deliberately unregistered.

The bad-product root has primitive public parameters/results and a private
product-valued dependency, so public-product signature refusal cannot substitute
for checking the registered nominal invariant. The ordinary private product is a
positive control for continued internal structural-product support.

## Bounded acceptance recipe (pending lease)

Compile ProductAliasGuard.lean freshly with the pinned Lean/Aeneas dependencies
and retain its source/module hashes. With the staged exporter and fresh outputs,
run each cases.json root using --closed-calls --nominal-types translation.json
source.llbc.json, following the exporter's actual CLI argument order. The two
positives must retain every source/codec/byte claim, kernel-check at unchanged
budgets, and print the final JSON completion ledger without sorryAx. Do not use
these fixtures to claim new Rust extraction or public product admission.

For every negative, require both output paths absent before spawning and after
normal exit1. Capture the actual complete diagnostic first. No new diagnostic
matcher/catalogue entry is pinned until that trace is reviewed; process/resource
failure is never refusal evidence. Save raw source, JSON, stdout/stderr, statuses
and exact hashes. No commands in this recipe have run during preparation.
