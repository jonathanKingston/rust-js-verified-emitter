# Paired write-order ambiguity probe

The bounded paired probe has now completed: two roots admitted, eight native/
legacy comparisons passed, and pinned Aeneas generated identical declaration
remainders. A subsequent [kernel check](proof/README.md) proved their functional
equality by `rfl`. See [RESULTS.md](RESULTS.md) and the separate exact
[evidence/](evidence/) archive. The frozen five-root evidence remains unchanged.
No Rust/heap preservation or shared mutable frontend support is claimed.

`order.rs` changes only whether `first.left = 7` executes before or after the
checked `second.left += 1`. Both functions should have the same successful
return and updated records. At second.left=u32::MAX, ordinary native/legacy
caller storage should differ: first.left=7 for write_before, original first.left
for write_after. The actual bounded observations are recorded in RESULTS.md.
The caller objects are distinct; there is no same-object alias test here.

Pinned Aeneas extraction produced identical functional declaration remainders
after removing only their own declaration names, as recorded in RESULTS.md.
These actual terms do not distinguish the observed failure-state effect order. Do not infer heap equivalence from functional
source equality or propose return-time copyback from this probe alone.

## Reproduction recipe (requires a serial slot)

Use the same pinned bundle and verified compiler as the prior storage probe.
The example variables below should be set to the actual checkout paths. Run
from the temporary directory so Charon/rustc metadata stays outside the source
checkout. Every extraction/emission result must be recorded honestly; do not
edit source/compiler to force admission. If either emitter root refuses, record
that refusal instead of running the paired Node comparison.

```sh
probe_repo=/Users/jonathankingston/.codex/worktrees/shared-backend-conformance-inventory/rust-js-verified-emitter
verified_repo=/Users/jonathankingston/.codex/worktrees/shared-backend-exporter-reuse/rust-js-verified-emitter
probe_bundle=/private/tmp/rust-js-verified-test/aeneas-bundle
probe_out=/private/tmp/storage-order-probe
mkdir -p "$probe_out"
cd "$probe_out"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
unset DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH LD_LIBRARY_PATH
"$probe_bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast --dest-file="$probe_out/order.llbc" -- --crate-name=storage_order --crate-type=lib --edition=2024 -C overflow-checks=on "$probe_repo/tools/storage-order-probe/order.rs" > charon.log 2>&1
rustc --edition=2024 -C overflow-checks=yes -C panic=unwind "$probe_repo/tools/storage-order-probe/native.rs" -o "$probe_out/native" > native-build.log 2>&1
cp "$verified_repo/dist/scalar.mjs" "$verified_repo/dist/scalar-add.mjs" "$probe_out/"
"$verified_repo/target/emitter/debug/llbc-emit-js" "$probe_out/order.llbc" "$probe_out/write_before.mjs" "$probe_repo/tools/storage-order-probe/write_before.bindings.json" > write_before.emit.log 2>&1
"$verified_repo/target/emitter/debug/llbc-emit-js" "$probe_out/order.llbc" "$probe_out/write_after.mjs" "$probe_repo/tools/storage-order-probe/write_after.bindings.json" > write_after.emit.log 2>&1
node "$probe_repo/tools/storage-order-probe/checks.mjs" "$probe_out/native" "$probe_out/write_before.mjs" "$probe_out/write_after.mjs" > node.log 2>&1
"$probe_bundle/aeneas" -backend lean "$probe_out/order.llbc" -dest "$probe_out" -namespace StorageOrder > aeneas.log 2>&1
```

The Node harness asserts eight native/legacy cases: four second.left frontiers
for each function, exact panic shape and post-panic caller storage, equality of
success observations and inequality of the two overflow observations. It does
not execute generated Lean or establish extraction correctness.

Inspect the actual generated Lean and original LLBC signatures/bodies. Record
whether there are backward functions, return tuples, failure effects and any
residual ordering distinction; compare exact body terms after removing only the
respective declaration name, not by rewriting away checks or guessing output.
Archive the original input, full LLBC, generated Lean/JS, configs, logs, compiler
binary/version hashes and any body comparison separately. Preserve the existing
`tools/conformance/evidence/` bytes and recorded results unchanged.
