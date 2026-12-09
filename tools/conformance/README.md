# Storage conformance probes

The five record probes now have a completed bounded native/legacy run and fresh
Aeneas extraction; see [RESULTS.md](RESULTS.md). The
[full original LLBC](evidence/reference_storage.llbc), selected provenance
excerpt, generated outputs and exact tested inputs are archived under
[evidence/](evidence/), with hashes in
[reproduction.json](evidence/reproduction.json). The scalar-cell probe remains
**UNEXECUTED**. These files remain outside build/verify entry points. No shared
frontend admission or general storage proof is claimed.

`reference_storage.rs` and its legacy binding configuration contain five small
source questions. Check each root separately: one refusal must not prevent
learning about an independent case. The shared adapters currently refuse the
reference locals/signatures; these are not new positive shared fixtures.

| Probe | Source-level observation |
| --- | --- |
| `local_call` | For left=0 return 1; at u32::MAX panic. Existing `src/update.rs` is the smaller already integrated local-borrow control. |
| `write_then_check` | For an ordinary caller-owned Pair with left=u32::MAX, record right=7 after the panic. Native control must catch unwind and inspect the same object; successful JS behavior alone is insufficient. |
| `observe_then_write` | With left=4, return the prior 4 while caller object becomes 5. Check zero-sign behavior independently. |
| `nested_call` | With nested left=4, observe nested left=5 and saved=4 in the original outer object. Record which projected-borrow forms extraction actually uses. |
| `distinct_arguments` | With distinct ordinary Pair objects, first.left=7, second.left increments, return 7. Passing the same JS object is a separate raw-boundary policy question with no valid-Rust same-borrow oracle. |

The table was written as source-level expectations; the bounded results and
actual generated output are separately recorded in RESULTS.md. Getters, proxies, nested aliases, shared
backing stores, reentrancy and duplicate mutable arguments need an explicit
boundary policy before negative/positive assertions are written.

`scalar_storage.rs` is a separate future-gap probe for direct `&mut u32` writes.
Do not silently include it in a claimed legacy-positive cohort.

Reuse current evidence before adding collection fixtures:

- `tools/byte_index.rs`: byte indexing and bounds.
- `tools/guard_order.rs`: effectful final guard/continue and different slice.
- `src/scanner.rs`, `tools/scanner_native.rs`, `tools/scanner.mjs`: scanner replay.
- `src/todo.rs`, `tools/todo.mjs`: Vec element records, mutable operations and
  explicitly reconstructed snapshots.
- `tools/record_value_fixture.rs`, `tools/llbc_records.mjs`: immutable by-value
  nested updates, public output isolation and primitive guard ordering.

When full usize64 source admission lands, add a separate full-width index probe
including 2^53-1, 2^53, 2^53+1 and usize::MAX: bounds must precede conversion to
Number. Current public primitive usize admission is absent, so those are not
current accepted-interface tests. Do not port benchmark adapters as compiler
rules or run browser timings to establish behavioral conformance.

## Executable controls

`reference_storage_native.rs` reads one request per line and prints JSON with
both the return/panic outcome and post-call caller-owned state. It catches unwind
with the mutated objects outside the closure, preserving mutation-before-panic
observations. Compile only in the allocated serial test slot, with overflow
checks and unwind enabled:

```sh
rustc --edition 2024 -C overflow-checks=yes -C panic=unwind tools/conformance/reference_storage_native.rs -o /private/tmp/reference-storage-native
```

After scheduled Charon extraction and legacy emission, run the control against
a module containing the admitted roots:

```sh
node tools/conformance/reference_storage_checks.mjs /private/tmp/reference-storage-native /absolute/path/reference-storage.mjs
```

For independent root admission, supply `ROOT=/absolute/path/MODULE.mjs` entries
instead. The harness compares only supplied roots, prints the actual count and
uses four frontier inputs per root (20 total only if all five roots are present).
It checks local borrowing, shared observation followed by mutation, projected
record mutation, mutation before overflow and two distinct mutable arguments.
It does not build, extract, emit or invoke a browser itself.

Add `--observe-same-object` only for a separately labelled **LEGACY-JS-ONLY**
observation of `distinct_arguments(pair, pair)`. That request is never sent to
the native control: simultaneous Rust `&mut` aliases are not valid source
behavior. The observation is logged, not asserted as an accepted future alias
policy. Getter/proxy admission and host reentrancy are separate open boundary
policies and are deliberately absent from these ordinary-object parity cases.

The main integration direction is explicit stable mutable storage identity and
ordered effects across calls, preserving writes before panic without function
return copyback. These probes test observations relevant to that contract; they
do not themselves implement it or prove source borrow validity.
