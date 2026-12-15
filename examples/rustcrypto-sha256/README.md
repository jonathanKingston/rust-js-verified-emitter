# Compile RustCrypto's portable SHA-256 compressor

From the Vetch root with the [pinned toolchain](../../README.md#compile-your-own-crate)
and Node 20 or later, run the normal entry point.

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/rustcrypto-sha256 \
  examples/rustcrypto-sha256/bindings.json target/crypto/compress.mjs
node examples/rustcrypto-sha256/check.mjs target/crypto/compress.mjs
```

Cargo resolves the original sha2 0.10.9 with force-soft and compress.
The optional `dependency_root` binding gives Charon one start path and
includes bodies from that dependency. The default LLBC emitter checks
that the selected public function has a structured body, emits its
same-crate definitions including private helpers and exports just that
entry. The original LLBC retains its dependency identities. There is no
vendored or edited copy, JS crypto host call, Wasm or Binaryen.

`compress(state, blocks)` writes back to eight u32 words. Pass a Uint32Array
or dense writable array, and an array of 64-byte Uint8Arrays or dense byte
arrays. The check uses NIST's padded abc block, then compares seven sets
of arbitrary states and blocks with native RustCrypto. It also exercises
split calls, malformed inputs and overlapping views. Use ordinary stable
JS data without proxies, concurrent writes or overridden built-ins.

The `fixed_arrays` binding enables array copy, mutable indexing and
whole-array writeback, scalar array constants and two-dimensional tables,
and slice iteration over fixed blocks. It supports a narrow iterator
combination of mutable u32 words zipped with exact byte chunks. It
requires materialized locals. Public array parameters are references to
fixed u8 or u32 arrays or shared slices of those arrays. This is an
experimental compiler extension with differential tests. There is no Lean
proof of the new lowering or the hash algorithm.

This entry point only compresses complete blocks. It does not call
`Sha256::digest` on the message or add any padding. The Rust adapter in
lib.rs is separate from the selected dependency root.
