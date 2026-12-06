# Rust todo demo

The todo domain lives in `src/todo.rs`. The pinned build extracts Charon LLBC and
emits `dist/todo.mjs` and its TypeScript declarations. It uses the same emitter
as the counter and scanner, with an opt-in collection profile.

## Owned values

The demo uses named records, `Vec<Task>`, `String`, and shared `&str`. Vectors
are dense JavaScript arrays and records are plain objects. A Rust move transfers
the value under Rust's ownership rules. The demo copies rows into a fresh vector
for each view so later updates cannot change an earlier result. A mutable record
borrow updates the original object. JavaScript callers must honor the Rust
borrowing contract and use ordinary data objects without accessors or proxies.

Strings are immutable, well-formed JavaScript strings. The emitter uses
`TextEncoder` for Rust's UTF-8 byte length and Unicode White_Space for
`str::trim`. Rust rejects empty and over-600-byte titles after trimming and
caps the list at 100 items. IDs increase on each successful add and survive
removals. Vector indexing and removal check the index before acting.

The profile recognizes the concrete standard library operations used by the app.
User-defined destructors, custom collection APIs, unchecked indexing, and mutable
string/slice operations are outside this slice. The module checks types at the
JavaScript input boundary. It relies on Charon's extraction, JavaScript's built-in
array and string operations, and the browser's UTF-8 encoder.

## Browser rendering

The build also produces `dist/todo-browser.mjs` from the browser bindings and
DOM adapter template. The adapter forwards submit, toggle, remove, and filter
events to Rust. It renders the rows, counts, and selected filter returned by
Rust's `view`. It inserts task titles as DOM text. The HTML and CSS are static.

## Persistence

Rust's version-1 snapshot stores the task records and the next ID. The selected
filter resets to All on reload. Restore validates the version, title limits,
task capacity, and strictly increasing nonzero IDs below the next ID. Valid
titles are trimmed again on restore. A failed validation returns a fresh model
without keeping partial data. The generated adapter handles local storage and
JSON transport. Its Rust-generated input guard rejects malformed snapshot
shapes before calling restore. Malformed JSON and unavailable storage also
start from Rust's empty model. A failed write leaves the current session usable.

The app uses a separate storage key from the earlier scalar-only prototype.

## Verification

The existing Lean suite still checks the scalar emitter, checked-add dispatch,
counter translation certificate, and Aeneas counter and scanner properties.
Todo state is exercised by replaying the same action sequence against native Rust
and the emitted module, including a snapshot round trip. Chromium checks the
actual page across reloads with valid, malformed, and unsupported snapshots,
plus continued use after a storage write fails. The text and collection lowering
and the complete todo app have test coverage. Lean coverage is unchanged.

The pinned build currently emits 9.6 KB for the model and 2.7 KB for the adapter,
about 3.4 KB gzipped as two ES modules. The browser page loads both directly.
