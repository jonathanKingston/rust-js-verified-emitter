# Existing DOM boundary behavioral controls

These tests add evidence for the stable Lean-generated BrowserBoundary and
BrowserPlatform modules. They introduce no Core HostCall, source admission,
normalizer, wire codec or public ABI change.

The additive storage and listener checks exercise the existing generated browser
boundary without changing it: native storage/parse failure versus normalizer
TypeError/other errors, semantic-invalid snapshots left to Rust restore, exact
getter order/payload identity, signed zero/Unicode/noncoercion, queued mount
callbacks, unmount failure cleanup, idempotent stop and listener-scope isolation.
The dedicated listener fixture is independent of focus-sensitive Todo UI editing;
the same checks are also invoked by the existing Todo browser document. A failed
whole Todo replay through a background CDP target stopped in its older blur test
before reaching the new controls, so it is retained as an unaccepted attempt.

The focused listener fixture is `browser/dom-host-lifetime-test.html`; the same
checks are called by the existing Todo browser test. Storage checks are called
by the existing `tools/dom_boundary.mjs` and can be executed with a supplied
unchanged generated module. Existing checks are retained.

Retained focused evidence: `/private/tmp/todo-typed-host-lifetime-01/report.json`
and `/private/tmp/todo-typed-host-evidence-01/behavior.json`. The raw full-UI
background-CDP attempt is `/private/tmp/todo-typed-host-browser-01`; it stopped in
the preexisting blur test before the new controls and is excluded. No performance
claim or shared-compiler TodoMVC conformance result is implied.
