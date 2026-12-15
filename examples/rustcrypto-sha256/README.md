# Compile RustCrypto SHA-256 to synchronous JavaScript

[lib.rs](lib.rs) calls `Sha256::digest(message).into()`. The crate uses
unmodified RustCrypto sha2 0.10.9 from Cargo.lock with the portable backend
selected. From the Vetch root with the [pinned toolchain](../../README.md#compile-your-own-crate)
and Node 20 or later, set `BUNDLE` to the Aeneas bundle directory and run

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/rustcrypto-sha256 \
  examples/rustcrypto-sha256/digest.json target/crypto/sha256.mjs
node examples/rustcrypto-sha256/check.mjs target/crypto/sha256.blocks.mjs
node examples/rustcrypto-sha256/check-digest.mjs target/crypto/sha256.mjs
```

```js
import { sha256 } from './target/crypto/sha256.mjs';
const digest = sha256(new TextEncoder().encode('abc')); // fresh 32-byte Uint8Array
```

The emitted module imports its sibling `sha256.blocks.mjs`. Keep them
together. The compiler also writes TypeScript declarations, the intermediate
`.ll` and `.blocks.llbc` files and the standard scalar runtime. Neither JS
module uses Wasm, Binaryen, a network service or a platform hash function.

The digest test checks exact re-emission from the saved wrapper IR, rejects
changed instructions, linkage and block dimensions, and compares 268
messages to Node's SHA-256. It includes every length from 0 through 260,
nonzero byte offsets and the million-a test vector. To also run the same
cases in Chromium with Playwright available, use

```sh
npm install --prefix target/crypto-browser --no-save --ignore-scripts playwright@1.61.1
target/crypto-browser/node_modules/.bin/playwright install chromium
NODE_PATH="$PWD/target/crypto-browser/node_modules" node examples/rustcrypto-sha256/check-digest.mjs target/crypto/sha256.mjs --browser
```

## How the full digest builds

The ordinary LLBC path cannot lower all the generic Digest trait calls.
[digest.json](digest.json) opts into two Vetch translations.

1. Charon extracts the portable dependency body. The LLBC emitter compiles
   the full compression loop and helper functions as described below.
2. For the entry, rustc inlines the high-level Rust code in a scalar
   release build. [Vetch's byte wrapper frontend](../../tools/byte_wrapper.mjs)
   translates that optimized LLVM IR to JS, including initialization,
   buffering, bit length, padding and output encoding. The only external
   Rust call left is `sha2::sha256::compress256`.

The binding explicitly maps that call to `sha2::sha256::soft::compress`.
In this version with `force-soft`, the public function casts the slice
of GenericArray blocks to a slice of byte arrays and delegates to the
selected function. Vetch checks the symbol, state size and LLBC signature
against the configured layout. It **trusts** the equivalence of those
Rust functions and the byte layout. Review this mapping when changing the
crate or features.

This experimental frontend expects trusted output from the pinned rustc,
a single unmangled `fn(&[u8]) -> [u8; N]` with an indirect result on a
64-bit little-endian target, forward branches, a small set of scalar
instructions and memory intrinsics, and a single configured block routine.
It rejects unsupported operations. Changes in rustc, target or optimization
may change the accepted IR. No Lean proof covers this frontend, the link
or the end-to-end digest. The example uses public inputs only and makes no
constant-time or production security claim.

## Compile only the portable compressor

For the LLBC-only build run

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

This compression-only entry point handles complete blocks. It does not call
`Sha256::digest` on the message or add any padding. The Rust adapter in
lib.rs is separate from the selected dependency root.
