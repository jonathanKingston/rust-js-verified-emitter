# Compact dispatch experiment

The opt-in Cargo feature `backend-js/compact-dispatch` replaces a private
incoming array with function-local slots. On the revised TodoMVC app,
the matched minified bundle shrank by 12,608 bytes (12.72%). The Brotli
saving was 129 bytes (0.83%). The original arrays compress well. These
measurements say nothing about runtime speed.

## Selection and semantics

Only functions already lowered to the local state loop are eligible.
The prototype limits the maximum block arity to 32 to bound both the
extra local declarations and the dependency scan. Wider functions use
the original array path. Forward-only functions keep their block calls.
There is no new source or ABI admission.

* Each block reads its validated parameter prefix. Unused higher slots can
  hold stale references until overwritten or the invocation exits. They
  cannot be read through that block's parameter map.
* Each edge writes in increasing destination order. A block snapshots any
  parameter used to the right of its original position on either successor.
  This preserves the old values through cycles and repeated operands.
  Checked array reads and removals also retain immutable operand bindings.
* Only explicit same-slot moves can disappear. An implicit option or Result
  payload occupies position zero. Its projection stays on the selected edge,
  before any other write, even when the target ignores the result.
  Instructions, checks, host calls, state changes and cleanup keep their
  order. The implementation uses the existing restricted Oxc builders.

[CoreControl.Slots.parallel_copy](../../proof/CoreControl.lean) proves that
left-to-right writes with the stated snapshot coverage and identity elision
produce exactly the prefix returned by the saved-environment transfer model.
The model treats instruction results and a successfully observed payload as
fresh sources. It assumes that the capture mask covers later reads. The Rust
selection algorithm, JavaScript observations, Oxc translation, source
extraction and whole-program equivalence remain outside this theorem.

## Example from the unchanged Rust app

The [escape-parity loop](../../browser-rust/todomvc/src/json.rs#L234) counts
trailing backslashes modulo two. Its successful match includes this update.

```rust
Some(before) => {
    rest = before;
    odd = !odd;
}
```

In the shared module, state 5 moves the selected payload to the last
position for the following block. The following excerpts retain the
generated identifiers. Both frontends produced the same bytes.

Default output

```js
if ($s3727_state === 5) {
    const $s3748_argument = $s3728_incoming[0];
    const $s3749_argument = $s3728_incoming[1];
    const $s3750_argument = $s3728_incoming[2];
    const $s3751_argument = $s3728_incoming[3];
    const $s3752_argument = $s3728_incoming[4];
    $s3728_incoming = [
        $s3749_argument,
        $s3750_argument,
        $s3751_argument,
        $s3752_argument,
        $s3748_argument
    ];
    $s3727_state = 7;
    continue;
} else {}
```

With the feature enabled, one temporary protects the old first slot.

```js
if ($s2781_state === 5) {
    const $s2796_argument = $s2782_slot;
    $s2782_slot = $s2783_slot;
    $s2783_slot = $s2784_slot;
    $s2784_slot = $s2785_slot;
    $s2785_slot = $s2786_slot;
    $s2786_slot = $s2796_argument;
    $s2781_state = 7;
    continue;
} else {}
```

## Measurements

Base revision `3769bd9cf01e5d05ab036a0cef144ded7c1ea92b` includes #211.
All numbers are bytes. Raw measures the emitted module only. For TodoMVC,
bundle the common `dist/todo-entry.mjs` with identical `dom-checked.mjs`,
`dom-idl.mjs` and `scalar.mjs`. For controls, use the module itself as the
entry. esbuild 0.25.12 uses `bundle: true`, `format: "esm"`, `target: "es2024"`,
`minify: true` and `write: false`. Node 24.22.1 applies gzip level 9 and
Brotli quality 11 to those minified bytes. Production is a separate reference.

| Workload | Build | Raw module | Minified bundle | gzip | Brotli |
|---|---|---:|---:|---:|---:|
| TodoMVC | Production | 74,908 | 42,117 | 12,540 | 10,846 |
| TodoMVC | Shared default | 349,170 | 99,083 | 18,885 | 15,468 |
| TodoMVC | Shared compact | 259,334 | 86,475 | 18,691 | 15,339 |
| Scan | Production | 1,085 | 547 | 355 | 309 |
| Scan LLBC | Default | 17,580 | 3,395 | 758 | 674 |
| Scan LLBC | Compact | 6,896 | 1,828 | 664 | 601 |
| Scan Aeneas | Default | 20,507 | 3,832 | 743 | 642 |
| Scan Aeneas | Compact | 6,297 | 1,739 | 626 | 559 |
| Counter | Production | 1,183 | 747 | 388 | 342 |
| Counter LLBC unit | Both | 3,045 | 869 | 331 | 279 |
| Counter Aeneas | Both | 2,367 | 781 | 303 | 247 |

The 23 dispatch functions fell from 192,385 to 102,549 bytes. All 1,605
incoming reads and 342 array initializations or transfers disappeared.
The 277 state guards and 319 transfers remain. The 320 forward block
functions total 70,636 bytes in both builds. The two counter modules are
each byte-identical across configurations.

| TodoMVC artifact | SHA-256 |
|---|---|
| Shared default JS | `1d84fca031dfd9122a44e3a695775296283cb081c14fec97ba5e53b3cb8d88ba` |
| Shared compact JS | `dd7f30aac3bb453fdf536afeb36299f48cf661fa96d2149ef6f5f129cfa297f4` |
| Shared declarations, both | `df1e9c04b70c12b323e0c63d0234004aadf5ca68705f28027f6c0756eb2d6d59` |

## Running the experiment

From the repository root with a private `CARGO_TARGET_DIR`, build the
shared emitter and run the backend tests.

```sh
cargo build --locked --manifest-path emitter/Cargo.toml --bin scalar-unit-emit \
  --features backend-js/compact-dispatch
cargo test --locked --manifest-path crates/backend-js/Cargo.toml --features compact-dispatch
```

Use that binary for the usual LLBC and Aeneas unit invocations. For the
private two-root Aeneas + Charon check, first stage the revised LLBC app
with that binary using `tools/verify_revised_app.mjs`. In the same Lean
environment and with the same staged inputs as `tools/build.sh`, run

```sh
node tools/verify_aeneas_revised_source.mjs --compact-dispatch \
  "$staged" "$aeneas" "$(command -v lean)" "$CARGO_TARGET_DIR"
```

Use fresh staging directories for each profile. Omit both the Cargo feature
and the verifier switch for the default. The verifier still requires repeat
emission, identical LLBC bytes, source witnesses and rejection checks.

## Local validation and remaining work

* Lean 4.36 checked the Core and browser models, the new transfer theorem,
  the revised Aeneas witnesses, the scanner certificates and the three
  counter certificates. The scanner validator rejected 22 mutations and
  a forged certificate. The counter checks rejected 16, 13 and 14 mutations.
* Both backend and emitter test suites ran in both configurations. Targeted
  checks included three-way rotation, fan-out, implicit leading payloads,
  signed zero, the width fallback, checked arithmetic, handles and getters.
* Native, Core and JavaScript scanner checks covered 4,247 histories,
  6,526 transitions and eight changing-length controls per frontend.
  The counter comparisons included 16,000 seeded observations per frontend.
* The private Aeneas build used Charon for live state and host authority.
  Both TodoMVC paths passed strict TypeScript, repeat output, the unchanged
  Chromium page and the production differential. Separate renderer,
  load, save and teardown checks exercised failures, ordering and cleanup.
  Local macOS headless Chromium 149.0.7827.55 was used. Full pinned Linux
  CI and the entire archived workload matrix remain unrun for this diff.

A next experiment could fuse single-predecessor forward blocks while
retaining joins and all checked observations. Measure compressed sizes
again before considering any default change.
