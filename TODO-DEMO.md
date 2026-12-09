# Rust TodoMVC

Open [the local demo](http://127.0.0.1:8000/browser/todo/) after running the
[pinned build](README.md) and serving the repository over HTTP. It follows the
[TodoMVC behavior specification](https://github.com/tastejs/todomvc/blob/master/app-spec.md)
and uses the pinned TodoMVC CSS packages.

## Application

The model in `src/todo.rs` owns task titles, stable IDs, completion, filters and
the snapshot format. The controller in `browser-rust/todomvc/src/lib.rs` handles
browser events, routing and persistence policy. The view in
`browser-rust/todomvc/src/view.rs` creates the interface, renders filtered rows,
sets focus for editing and updates the counter and controls. Visible tasks keep
the same DOM row and input elements while their state changes. All three are
extracted with Charon and emitted to one JavaScript ES module. The HTML document
loads the module and stylesheets. Rust supplies the app markup at mount and
writes untrusted task titles through `textContent`.

The controller uses a fieldless Rust `#[repr(u32)]` action enum. Listener
registration sends its numeric tags, and the callback recognises those same
tags before dispatching on named variants. Unknown `u32` codes are ignored.
The Rust callback validates codes with `Action::try_from(code)`. The compact
emitter combines that validation and the dispatch into one JavaScript switch
with numeric cases and an explicit default.
The controller, model and view use a fieldless `Filter` enum with `All`,
`Active`, and `Completed` variants. JavaScript carries the existing numeric
tags, and generated guards accept only those three values. An unknown hash
selects `All`. The controller calls typed model operations directly. The
standalone replay API validates its numeric action and filter tags before
passing them to the model.

The active edit is an `Option<u32>` containing a task ID. On the JavaScript
app object this is `null` or `{ value: id }`. The stored task snapshot keeps
its existing format.

The shipped behavior includes add, edit, single and bulk completion, remove,
clear completed, active counts, and filters at `#/`, `#/active` and
`#/completed`. Enter and blur save edits, Escape cancels them, and an empty edit
removes the task. The selected route comes from the current URL on reload.

The version-1 `todos-rust-llbc` snapshot stores each `id`, `title` and
`completed` flag and the next ID. Rust rejects unsupported versions, blank
titles and invalid or non-increasing IDs. It discards the whole invalid
snapshot. The generic host reads and writes JSON through localStorage, and
a storage error leaves the current session usable. The TodoMVC app uses its
own storage key.

## DOM crate

`browser-rust/js-dom` exposes a small subset of the DOM with distinct Rust
`Element`, `Event` and `Listener` types. Query and closest use
`Option<Element>` for missing nodes. The app uses delegated listeners and
detaches them on unmount. The host discards event and node handles when their
current Rust callback returns. Handles are never reused and each use checks
the browser class, including the input-element requirement for value and
checked operations. Native event accessors check events across browser windows. The host also detaches listeners if mount fails.

The build regenerates `query`, `query_in` and `set_text` from the curated
`@webref/idl@3.86.0` snapshot. Weedle2 parses the snapshot after the generator
skips the standalone `[Exposed=*]` annotations that version 5.0.0 cannot parse.
The build checks the checked-in Rust wrappers against fresh output and
compares the projected ABI to the Lean host contract.

The binding specifications select the native member, Rust entry points, and
foreign symbol for each operation. The resolver discovers where each member
is declared through the IDL graph. For this snapshot, it follows
`ParentNode` for both query receivers and `Element`'s inheritance from
`Node` for `textContent`. A shared renderer emits the wrapper
functions and retains the existing handle-zero convention and non-null
setter input. Oxc builds the native dispatch in `dist/dom-idl.mjs` using the
resolved member names. The Lean-generated host supplies the browser call and
assignment capabilities, scoped handles, listener dispatch and existing argument
and result guards.
Native DOM and storage behavior remains part of the trusted browser platform.

## Supported Rust and verification

This slice uses concrete owned `String` and `Vec`, named records, shared and
mutable borrows, unsigned integers, Boolean and integer branches, loops and
concrete `Option` construction, matching, and field projection. JavaScript
represents `None` as `null` and `Some(v)` as `{ value: v }`. Rust string
inputs use well-formed Unicode and `str::trim` uses Unicode White_Space.
Native fixtures compare edits, bulk actions, snapshots, filtering, Unicode,
stable task IDs and detached copies against the emitted model.

The build verifies the actual LLBC host signatures against the Lean-generated
manifest. Lean proves the modeled boundary admits only checked arguments and
typed results, decodes a successful `u32` without changing its value, and
recovers missing state for a malformed snapshot. See
[the proof boundary](EMISSION-PROOF.md#typed-browser-host-boundary) for its scope.
The suite rejects altered host signatures, invalid JS argument and result types,
stale or wrong-kind DOM handles, and using an event as an element in Rust.
Chromium exercises the app's behavior, persistence failures and listener removal.

## Browser payload

The page loads one generated ES module, `dist/todo-app.mjs`. The compact
profile keeps source-derived function names, forwards single-use temporaries
where evaluation order permits, and shares record guards. Pinned esbuild links
the checked modules with normal formatting and full identifiers. The original
emitted modules remain available for inspection and diagnostics.

| Startup JavaScript | Raw | Gzip |
| --- | ---: | ---: |
| Previous five-file Rust build | 41.5 KB | 10.3 KB |
| Readable Rust bundle before Web IDL dispatch | 31.4 KB | 7.4 KB |
| Rust bundle with Web IDL dispatch | 32.2 KB | 7.7 KB |
| [Published vanilla TodoMVC](https://todomvc.com/examples/javascript-es6/dist/) | 12.1 KB | 4.5 KB |

Run `python3 tools/todo_size.py` after the build to measure the bundled and
separate modules. The comparison compresses each served JS file separately
with the same gzip settings and excludes CSS and HTML.

The upstream TodoMVC Cypress suite at `ff43b02e59dfa604386bb382034b2cd07c2bcd8a`
passed all 29 checks in Electron 138. The temporary harness pointed at this
demo, read tasks from its versioned snapshot, used the current Cypress spy
reset method, and re-queried the persisted rows after reload.
