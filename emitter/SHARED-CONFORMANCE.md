# Shared-backend workload and conformance inventory

Production continues to use the existing emitter. Shared paths are opt-in.
Workload success, complete admission/boundary conformance, Python-tooling removal,
and general formal preservation are separate milestones.

| Workload | Observed status | Next actual blocker / acceptance |
| --- | --- | --- |
| Unchanged `src/scanner.rs`, LLBC/Core/Oxc | Compiles; separate 300-case and 4,247-history cohorts pass, including native/Core/legacy/JS comparisons, TS and one fresh browser document | The observed changing-own-length gap is fixed by conservative dominating-bound reuse; eight Node/browser controls and a separate fresh 4,247-history cohort pass. Complete combined gate/publication remain required, with broader boundary/edge coverage still distinct. |
| Same scanner, Aeneas/Core/Oxc | The unchanged scanner exports and lowers through Core/Oxc on its explicit 64-bit source target. Its source and byte certificate checked in one cohort. A separate runtime cohort passed all 4,247 histories, 6,526 Core transitions, eight getter cases, strict TypeScript and Chromium. | Run the combined source, provenance, behavior and browser gates on the integration tree before merging. The Rust-to-extraction and Core-to-JavaScript proof bridges remain open. |
| Unchanged `src/todo.rs`, LLBC/Core/Oxc | Exact retained source artifact probed; all eight roots strictly refuse | Aggregate/new_model first needs `Vec::<Task>::new` at line90. Other first refusals involve mutable Model/Vec and string/field borrows. Prepared flat private record storage does not cover these. |
| Original browser TodoMVC, LLBC/Core/Oxc | The three original Rust exports compile together from the revision in [the fixture pin](../tools/fixtures/original-todo-revision). The [pinned gate](../CI.md) compares freshly emitted output with the existing emitter in Chromium and checks the declarations. | The revised production app remains on its separate existing path. |
| Revised browser TodoMVC, LLBC/Core/Oxc | The real two-export source has a checked fixed-order `unmount`. The private DOM lookup, storage read wrappers, owned restore and markup installation have focused tests. The constructor plan checks the original state moves, named handler wrappers, seven registrations and cleanup. The checked route runs against both an owned model and a live callback model in focused tests, including DOM errors and host exceptions. | The shared external mode still refuses `mount`. The private load now decodes and restores the real Rust storage format. Its dedicated differential checks native results and the production model with controlled hosts. The named submit and conditional save/render callers pass isolated source and effect checks. The original private load and save now run together on an owned model. The test adapter checks exact native storage bytes, fresh handles, quota errors and host throws. A separate live writer fixture matches the save segment of the production submit callback. It repeats vector captures, stages row fields in order and checks the detached values before entering the owned encoder. Malformed late values have separate refusal tests, outside the typed agreement claim. Full application assembly still needs the renderer and remaining handler links. A constructor plan alone does not authorize output. |
| Unchanged `src/todo.rs`, Aeneas/Core/Oxc | The generated Lean elaborates. `new_model` and `dispatch` refuse with `Vec<Task>` as their first unsupported functional type. | Add the typed owned-vector and composite-record semantics those actual roots require. |
| Original browser TodoMVC, Aeneas/Core/Oxc | The [retained application check](../tools/verify_aeneas_todo_retained.sh) assembles all three exports with no fallback, using checked source, host and closure witnesses for this revision. Chromium replay and all 13 ABI controls agree with the existing emitter. Strict TypeScript and repeat emission pass. | The [pinned CI gate](../CI.md) regenerates the scoped witness set and runs the complete original app. General source and target preservation and revised-app admission remain separate. |

The real observed scanner exotic-input counterexample uses a view `[35,32]`
with an own length getter yielding `[2,2,0]` and repeating the last value.
The existing optimized scanner returns `{phase:1,headings:0}` after three reads;
the initial shared output throws `Rust panic`. A second `[2,2,2,0]` sequence also
produces differing results. These initial failures are retained. Generic bounds reuse at `2fa75b0` now
matches both outcomes/read counts and six further getter controls. It retains
the existing public policy and failure order; unproved paths fall back to the
original check. This does not establish complete exotic-input coverage.

Remaining existing-emitter coverage includes owned vectors/composite recursive
values; Unicode strings/str; Option/Result data; numeric enums/TryFrom; public
mutable references; nested borrowing, movement, aliasing and failure-state
semantics; host DOM imports and callback lifetimes; and untested admission,
budget, declaration and boundary cases. Fixed private arrays do not establish
Vec, public slice or source-write support. Accepted P production semantics must
stay distinct from the broader G experimental LLBC policies.

Aeneas success projections alone do not establish heap state after a failing
mutation. Effect/state provenance or an error carrying the preceding state is
needed before those mutable operations can be admitted. Target-dependent usize
must come from actual source metadata and an explicitly compatible Lean model,
never the compiler host's width.

There is no shared Core-to-Wasm backend yet. Existing native-Rust Wasm controls
are independent reference controls. Compiler implementation uses Rust/Lean/Oxc;
Python validation/orchestration tooling remains. Small checked model facts,
source/byte certificates and passing tests do not close actual frontend,
TypeFact/alias/heap, JS representation, Oxc printing or minifier proof bridges.

Ready foundations are merged only after their dependency-ready combined tree
passes the full gate. Prepared arrays/storage/reference work stays draft until
its actual consumer and acceptance are demonstrated. Production default changes
also require complete conformance, review and scoped performance evidence.

The pinned original browser TodoMVC LLBC SHA-256 is
`079a2d0fa9c6e0ea2f4b9efd59cfb6d1ddbde3ec854da9b47221b26af444aeba`.
The earlier refusal probes for this extraction remain in
`todo-full-workspace-gap-03`. The completed browser runs are functional
comparisons for the original workload. This inventory reports no timings.
