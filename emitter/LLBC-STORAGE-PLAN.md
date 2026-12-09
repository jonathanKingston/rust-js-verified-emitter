# LLBC storage metadata preparation

This library analysis first landed as a planning-only stage. It is now consumed
by the opt-in LLBC private-storage lowering documented in `LLBC-STORAGE.md`.
The analyzer itself emits no Core or JavaScript. The legacy decoder retains its
permissive handling of omitted safety/ABI/pointer metadata; strict presence
checks apply only to selected storage components.

The shared decoder now retains reference region JSON, signature ABI/safety,
call safety and borrow pointer metadata. The planner returns typed nominal
record/local IDs, checked flat places, reference access and region identities,
address-taken local IDs and borrow/callee sites. Region identities are not a
lifetime proof; signature/body region binders are not equated by numeric ID.
Reference argument compatibility compares pointee/access, retaining each region
separately rather than asserting their equality.

The structural slice is local, safe Rust-ABI definitions with closed direct
calls. Nongeneric inherent methods must match their declared Self record.
Region-only parameters are retained; other generic requirements refuse. Records
are flat u32/bool products. Public and returned references, scalar cells, nested
records, whole-record moves/copies, drops, loops and reference-bearing branch
control flow refuse. A `TwoPhaseMut` reservation permits only local scalar `Use`
preparation before its consuming call, plus storage markers and fake reads;
competing borrows, checked arithmetic and writes refuse. This is an intentionally
restricted pattern, not general two-phase borrow semantics.

Pointer metadata must decode as a unit ADT constant with no variant or fields
and a unit-tuple type. Missing/null/unknown metadata refuses planning. Record
field annotations and receiver/dereference shapes are checked against declared
locals/layouts. Private call arity, argument access/pointee, result and trivial
unwind-resume cleanup are checked. Every reachable required definition is visited
by declaration identity; no Rust spelling determines storage eligibility.

The plan supplies checked structure and initialization facts to the existing
scalar lowerer; its output is not itself a validated executable program. The
integrated path allocates planned owned locals at their initial aggregates and
checks a present full trait implementation table before source admission.
General move/lifetime validity, call-boundary region substitution and actual
source/TypeFact/CFG preservation remain open. No new Core semantic contract is
introduced here. Storage capabilities do not prove Rust uniqueness or lifetimes.

## Evidence and tests

`tests/fixtures/storage-plan/` contains exact selected entries from existing
extractions, explicitly labelled excerpts. `provenance.json` records full input
hashes and selected IDs. The reference-storage source is the archived #57 probe;
the counter input is the previously recorded ordinary update_mut extraction.
No new Rust extraction, native comparison, browser or Lean check is implied by
planning tests. Mutated copies exercise refusals and are synthetic negatives.
The recorded legacy local_call module is retained as an exact generated-byte
control: retained metadata and omitted metadata must both reproduce those bytes.

Targeted tests check actual local Mut/reborrow chains and the actual inherent
method, metadata absence/corruption, ABI/safety, region and signature mismatches,
public reference refusal and the separate integrated compiler path. Existing emitter and
shared frontend regression suites remain required for compatibility. Planning
tests alone claim no Lean result; the integrated stage adds a separately scoped
conditional place/effect model, detailed in LLBC-STORAGE.md. Actual source,
interpreter, JavaScript and Oxc bridges remain open. Pure Aeneas successful
results must never be used to infer pre-panic writes.
