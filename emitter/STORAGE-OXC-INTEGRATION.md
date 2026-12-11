# Current-prefix Oxc record storage

Private checked Core record storage now lowers with restricted Oxc AST builders.
Share/project retain identity, snapshot/allocation/by-value writes deep-copy each
occurrence, linking keeps explicit identity, and writes execute before later errors.
Read-only aliases remain live rather than frozen. Helpers are hoisted together.

Public reference parameters/results and all array operations remain refused. No
Rust borrow frontend or new structural object ABI is admitted. Core type/access
facts guard lowering; actual preservation of those facts remains an open proof.

105 fresh backend/emitter test executions and both strict all-target lints passed.
The retained-heap regression uses caller-owned Core storage and, separately, a
clearly labelled test-only alias adapter over a local generated JS copy; it adds no
raw-source product escape hatch. Six profile/width combinations observe caller and
callee writes before a trap, skipped later writes, live readonly aliases and old
immutable snapshots. All four generated diagnostic lanes passed fresh Node checks.

Current modules, HTML and adapter match an earlier separately recorded Chrome158
correctness document byte-for-byte. This is identity evidence, not a new browser run.
The final main-combined Linux gate will freshly check its browser fixture. No source,
heap/alias/nativeJS/printing preservation or complete Rust-to-JS proof is claimed.
