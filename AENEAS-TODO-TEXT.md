# TodoMVC borrowed text in the Aeneas path

The unchanged `src/todo.rs` at the `dcd9f4c` compiler checkpoint reaches the
functional exporter for `TodoCoreModel.add` and exits 1 with
`unsupported or erased nominal functional type: Aeneas.Std.Str`. It emits
neither the interchange document nor the Lean certificate. The scalar caller
fixture `ignore_str` reproduces the same refusal with a single unused operand.

The pinned Aeneas module defines `Str` as `Slice U8`. The kernel probe constructs
a one-byte value containing `0xFF` at that type. A Rust `&str` excludes that
value, and Core `Value::Str` stores a Rust `Arc<str>`. A source bridge therefore
needs explicit UTF-8 validity evidence or a checked decoder and a corresponding
proof domain. Decoding with replacement loses byte identity. The browser text guard already requires a primitive, well-formed UTF-16
string before encoding. The shared entry should apply the same guard, including
rejection of lone surrogates and coercible objects.

The actual `add` declaration depends on three generated opaque constants.
Selecting each corresponding constant directly in the independent fixture
refuses with `source has no unfolding theorem`, even when the Rust arguments
in the caller are literals. A type codec alone cannot give these three operations
a source certificate. The next source prerequisite is checked Lean definitions
for the pinned `str::trim`, `str::is_empty`, and `String::from<&str>` source
operations. Their identities and types need to be bound by extraction. The
ordinary closed-source certificate must then check the definitions.

The shared Core/Oxc lane already has private `Str` values and `StringFromStr`.
Public borrowed text inputs and the text operations `trim` and `is_empty` need
a shared contract before the actual root can use them. The LLBC owned-text control exercises the existing conversion. The legacy
emitter's Rust-whitespace implementation is in `emitter/src/owned.rs`. Native
TodoMVC preserves U+FEFF, removes U+0085, and preserves combining marks and
embedded NUL. JavaScript's `.trim()` gives the opposite results for U+FEFF and
U+0085.

A separate scalar-field mutation fixture reaches the public product refusal
for a Rust `&mut` function translated to `Result (Bool × State)`. The actual
`add` result has the same outer shape, and its model also contains a vector
and an enum. The closed-source record codecs currently refuse vector and enum
parameters. These are additional admission checks to address after the opaque
text operations; the compiler still refuses the actual root first at `Str`.

Run the bounded local probe with the compiled checkpoint artifacts.

```sh
node tools/aeneas_todo_text_probe.mjs STAGE BUNDLE LEAN EMITTER CHECKER
```

It extracts the unchanged Todo source and the independent fixture into a fresh
directory, checks the exact refusal and the missing outputs, and writes the
commands, artifact hashes, diagnostics, and case counts there. The accepted
scalar control checks the source and exact interchange bytes and rejects stale
bytes. Its two native/Core/Oxc rows and the separate LLBC owned-text row are
controls. The eight actual TodoMVC `add` rows run on native Rust.
