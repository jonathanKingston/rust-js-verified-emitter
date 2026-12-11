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

The ordinary closed-call probes and the prior proof-only modes refuse
`Option Aeneas.Std.U32` in `App.editing`. Add the
`--private-optional-u32` suffix after the other private flags to enable the
checked option type, constructors, parameters and record fields. This
requires the `--private-product-results` envelope, which the public emitter
and checker refuse. The proof covers `None`, `Some(0)` and `Some(u32::MAX)`,
a closed call, a private record update, and wrong-width and malformed
witnesses. Option matches and other payload types retain their refusals.

With the option flag enabled, the three roots reach different boundaries.

- `mount` reaches the `Option TodoMvcModel.todo.Snapshot` binding from
  `dom_read_json`. The direct host probe refuses the opaque declaration.
  This is the shared optional snapshot host return.
- `on_event` reaches `Aeneas.Std.core.result.Result TodoMvcModel.Action Unit`
  at action conversion.
- `unmount` first reaches `Aeneas.Std.Usize`. With the existing verified
  source-target path and the retained 64-bit LLBC metadata, it reaches
  `Vec.len` on `App.listeners`. The listener fixture checks equality with
  the shared Core length model and retains the source width bound. The
  direct removal probe still reaches the opaque host declaration.

The separately probed `TodoMvcModel.todo.new_model` passes the source,
callee and byte checks against the same `TodoDom` module. The editing
fixture connects the typed Aeneas value for the actual `App.editing`
field to the existing `CoreOptionalU32` proof through identical
32-bit payloads.

## Focused replay

    node tools/aeneas_private_optional_u32.mjs STAGE BUNDLE LEAN EMITTER CHECKER
    node tools/aeneas_todo_browser_roots.mjs STAGE BUNDLE LEAN CHECKED_BROWSER LLBC CORE_OPTION_LEAN CORE_VECTOR_LENGTH_LEAN

STAGE contains the updated `ExportAeneasScalar` object and its pinned supporting
proofs. CHECKED_BROWSER points to the retained `TodoDom`, its manifest and
completion receipt. CORE_OPTION_LEAN points to the existing
`proof/CoreOptionalU32.lean` from the shared TodoMVC integration. The final argument points to its
`proof/CoreVectorLength.lean`. The replay
produces local receipts, including the exact root diagnostics and a rejected
constructor byte mutation. These checks cover private source and artifact
evidence. Browser execution remains a separate gate.
