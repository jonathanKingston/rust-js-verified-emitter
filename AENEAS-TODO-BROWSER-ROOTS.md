# Aeneas TodoMVC browser root probes

The probes reuse the checked `TodoDom` module from the unchanged browser Rust
extraction, with the pinned Aeneas Lean printer repair at
`fe27db2b1e1a03cd27c92d279b0c44665d74ef56`. The replay checks the source,
LLBC and imported object hashes against the retained generation receipt.

The standalone exporter hits its 4 GiB interpreter cap on this module.
The focused driver calls `AeneasExport.fromEnvironment` in a Lean command
that has already imported `TodoDom`. Both drivers use the same exporter
logic. The generated certificate still independently checks source, callee
and exact JSON bytes.

The ordinary and proof-only closed-call probes for `mount`, `on_event`
and `unmount` all refuse `Option Aeneas.Std.U32`. The common field is
`App.editing`. The separately probed constructor `TodoMvcModel.todo.new_model`
passes the source, callee and byte checks against the same `TodoDom` module.

The editing fixture connects the actual `Option U32` field to the existing
`CoreOptionalU32` proof through identical 32-bit payloads. Lean checks both
conversion directions, roundtrip on the field, `None`, zero, the maximum
payload and malformed object field lists. The fixture leaves the exporter
signature refusal in force until the Aeneas adapter can carry the optional
value through the shared route.

The retained source also exposes the next dependencies for the effectful
paths. Direct probes of `dom_read_json` and `js_dom.Listener.remove`
reach a callee with no unfolding theorem. Mount needs the approved optional
snapshot host return and ordered listener registration. Unmount needs the
approved listener removal effect and an explicit relationship to the shared
mutable receiver contract.

## Focused replay

    node tools/aeneas_todo_browser_roots.mjs STAGE BUNDLE LEAN CHECKED_BROWSER LLBC CORE_OPTION_LEAN

STAGE contains the updated `ExportAeneasScalar` object and its pinned supporting
proofs. CHECKED_BROWSER points to the retained `TodoDom`, its manifest and
completion receipt. CORE_OPTION_LEAN points to the existing
`proof/CoreOptionalU32.lean` from the shared TodoMVC integration. The replay
produces local receipts, including the exact root diagnostics and a rejected
constructor byte mutation. These checks cover private source and artifact
evidence. Browser execution remains a separate gate.
