# SHA-256 and HMAC-SHA-256 compiler comparison

The [unmodified RustCrypto SHA-256 example](../rustcrypto-sha256) runs as
synchronous JavaScript through Vetch. On this M1 Max the median 1 KiB digest
in Chromium took 768 µs through Vetch, 18 µs through Binaryen,
3.8 µs in direct Wasm and 12.6 µs with SJCL.
The minified Vetch build of RustCrypto transferred in 7,228 Brotli bytes
for SHA-256 alone. All other measured bundles include HMAC as well.

The two Vetch rows have different inputs. One compiles the established
RustCrypto digest. The other compiles a small portable Rust implementation
of both algorithms. Binaryen is an independent Wasm-to-JS comparison.
These are warm measurements on one machine using public fixtures only.
No production API, deployment, constant-time claim or side-channel assessment.

## Reproduce

Start with this checkout including the experimental byte wrapper frontend.
Use the [repository prerequisites](../../README.md#compile-your-own-crate),
including nightly-2026-11-25, Lean 4.36.0 and the pinned Aeneas bundle with
Charon 0.1.336. The measurements used Node 26.7.0. Run from the repository root.

```sh
export BUNDLE=/absolute/path/to/aeneas-bundle
rustup target add wasm32-unknown-unknown
cd examples/crypto
npm ci --ignore-scripts
npx playwright install chromium
npm run build -- "$BUNDLE"
npm test
npm run bench
```

The build runs the documented `bash tools/compile_crate.sh` path, checks the
bytes and proofs, builds native and Wasm targets, translates the RustCrypto
binary with wasm2js and measures sizes. `npm test -- --node-only` skips the browser.
`npm run bench` repeats correctness checks before writing `out/results.json`.
[Captured results](results.json) include every measured sample and file list.

Try the direct RustCrypto build after compilation.

```sh
node --input-type=module -e '
  import {sha256} from "./out/direct.mjs";
  console.log(Buffer.from(sha256(new TextEncoder().encode("abc"))).toString("hex"));
'
```

## What ran

| Name | Computation and boundary |
| --- | --- |
| SJCL | [Stanford library](https://crypto.stanford.edu/sjcl/) npm 1.0.8, identical core sources in both engines. Only sjcl, bitArray, codecBytes, sha256 and hmac, concatenated with an ES export. Includes conversion to and from bit arrays. |
| RustCrypto via Vetch | [Entry](../rustcrypto-sha256/lib.rs) translated from optimized rustc IR by Vetch, linked to the LLBC-emitted [compressor](golden/direct.blocks.mjs). The [binding](../rustcrypto-sha256/digest.json) asserts the equivalence of compress256 and the soft backend. SHA-256 only. |
| Portable via Vetch | [Rust](portable/lib.rs) implements padding, schedule, rounds, digest encoding, key normalization and HMAC. Default LLBC emitter produces [portable.mjs](golden/portable.mjs) and imports [scalar.mjs](golden/scalar.mjs). [Adapter](adapters/vetch.mjs) converts Uint8Array to ordinary arrays and validates output. One u32 per byte, a match for round constants, explicit rotate shifts. |
| RustCrypto via Binaryen | [RustCrypto calls](upstream/lib.rs) → wasm32-unknown-unknown → Binaryen 123.0.0 `wasm2js -O3 --enable-bulk-memory --enable-sign-ext`. The resulting `out/rustcrypto.mjs` runs synchronously with a JS array buffer and needs no .wasm at runtime. This bypasses Vetch. |
| Portable Wasm | The same Rust as Portable via Vetch, widened inside the [Wasm wrapper](wasm/lib.rs). |
| RustCrypto Wasm | The actual binary fed into wasm2js. Both Wasm builds use release, LTO, one codegen unit, stripped, no host imports. The shared JS adapter copies key and message into memory and copies the result back. |
| Native | Same RustCrypto calls on arm64, release, measured inside the process. |
| Web Crypto | Separate asynchronous digest or raw HMAC key import plus sign, serially awaited. |

RustCrypto uses sha2 0.10.9 with `force-soft` and hmac 0.12.1, both without
default features. This controls for backend selection. Native is also the
software path. The direct Vetch entry takes a message. Other JS adapters also accept an optional key. Each returns a fresh
32-byte Uint8Array. Instantiation, file access, hex parsing and test logic stay
outside timed calls. The lab caps Wasm input at 1,000,000 bytes and keys at
256 bytes and assumes single-threaded use. The portable code copies the full
padded input and models the length as a u32 before writing the bit count.
It is a bounded, one-shot comparison.

## Checks and proof boundary

- [Fixtures](fixtures.mjs) include both [NIST worked messages](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf), a million `a` bytes from [RFC 6234](https://www.rfc-editor.org/rfc/rfc6234.html) and [RFC 4231](https://www.rfc-editor.org/rfc/rfc4231.html) cases 1, 2, 3 and 6. Fixed expected hex must also match Node crypto.
- Another 260 deterministic comparisons against Node crypto cover 26 message lengths, SHA plus nine HMAC key lengths per message. These include empty inputs, 55/56, 63/64/65, 119/120 and 127/128/129 bytes, and keys either side of 64 bytes.
- The direct Vetch digest passed all 29 SHA cases plus the separate 268-length [digest check](../rustcrypto-sha256/check-digest.mjs) during the build. The native build and every SHA + HMAC synchronous route passed 267 cases. Node and Chromium each ran original and minified code. The harness disabled WebAssembly and fetch during JS imports and calls. Playwright fulfilled local modules in memory and rejected other requests. Both Web Crypto runs matched 241 outputs and returned DataError for the 26 empty key imports.
- [Lean](Words.lean) proves Ch, Maj and the four sigma identities on arbitrary 32-bit words. It then proves a hand-modeled round equals the [FIPS 180-4](https://csrc.nist.gov/files/pubs/fips/180-4/final/docs/fips180-4.pdf) round for arbitrary state, constant and schedule word, and checks NIST's first round for abc.
- A separate Lean IO check compares both direct RustCrypto modules, the portable module and the portable runtime with [exact byte snapshots](golden). Appending one space to any file independently must fail. The snapshots pin this toolchain and may differ on other targets. These are regression checks. There is no machine-checked link from the round model to Rust, LLBC or JS evaluation, and no proof of padding, iteration, HMAC, minification, Binaryen or end-to-end correctness.

## Transfer sizes in bytes

The direct Vetch row covers SHA only. Other rows cover SHA and HMAC.
Each includes its adapter and required runtime. Original sums separately compressed files. Minified bundles JS with
esbuild 0.25.12 for ES2022 and adds any unchanged Wasm binary as a separate
file. gzip uses level 9 and Brotli quality 11. Excludes the harness, fixtures,
declarations, compilers, source maps and browser or native runtime. The JS
translation excludes its build-time Wasm input. No full SJCL distribution is
counted.

| Route | Raw | gzip | Brotli | Min raw | Min gzip | Min Brotli |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SJCL | 17880 | 6273 | 5336 | 5225 | 2128 | 1961 |
| Portable via Vetch | 18803 | 5149 | 3602 | 7943 | 3673 | 2900 |
| RustCrypto via Vetch | 48658 | 11896 | 7622 | 24653 | 9708 | 7228 |
| RustCrypto via Binaryen | 131867 | 20500 | 15686 | 46750 | 14668 | 11365 |
| Portable Wasm | 22844 | 9621 | 8258 | 22533 | 9436 | 8108 |
| RustCrypto Wasm | 26130 | 9831 | 7913 | 25819 | 9646 | 7763 |

## Warm median microseconds per call

Apple M1 Max, Darwin 25.6 arm64, Node 26.7.0 and headless Chromium
149.0.7827.55. Original modules, one warm-up batch then seven timed batches,
median of batch means. For 32 B, 1 KiB and 64 KiB the synchronous batches
used 3,000, 500 and 12 calls. Web Crypto used 1,000, 500 and 100. HMAC
recreates the 32-byte key context every call. Input and output conversions
are included. Browser timer quantization, JIT state, GC and system load
limit precision. Native has no JS boundary. No cold-start measurements.

| Engine | Route | SHA 32 B | HMAC 32 B | SHA 1 KiB | HMAC 1 KiB | SHA 64 KiB | HMAC 64 KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Native | RustCrypto | 0.23 | 0.81 | 5.46 | 4.81 | 234.01 | 309.12 |
| Node | SJCL | 1.86 | 8.54 | 14.13 | 16.51 | 1266.98 | 2637.12 |
| Node | Portable via Vetch | 10.09 | 53.30 | 293.33 | 370.86 | 25229.10 | 26882.58 |
| Node | RustCrypto via Vetch | 249.11 | — | 3000.57 | — | 65736.19 | — |
| Node | RustCrypto via Binaryen | 5.43 | 5.13 | 17.39 | 20.75 | 1069.63 | 1021.05 |
| Node | Portable Wasm | 0.79 | 4.13 | 10.08 | 13.82 | 607.34 | 598.20 |
| Node | RustCrypto Wasm | 0.37 | 1.16 | 3.92 | 4.74 | 230.07 | 243.73 |
| Node | Web Crypto (async) | 18.37 | 42.75 | 12.14 | 25.93 | 51.97 | 85.87 |
| Chromium | SJCL | 0.97 | 3.67 | 12.60 | 15.60 | 750.00 | 750.00 |
| Chromium | Portable via Vetch | 3.10 | 10.87 | 62.40 | 78.40 | 4758.33 | 5008.33 |
| Chromium | RustCrypto via Vetch | 49.43 | — | 768.00 | — | 45291.67 | — |
| Chromium | RustCrypto via Binaryen | 3.57 | 4.60 | 18.00 | 21.20 | 2350.00 | 2350.00 |
| Chromium | Portable Wasm | 0.77 | 2.93 | 8.60 | 12.00 | 516.67 | 575.00 |
| Chromium | RustCrypto Wasm | 0.40 | 1.10 | 3.80 | 4.60 | 233.33 | 225.00 |
| Chromium | Web Crypto (async) | 1.80 | 3.60 | 2.00 | 4.40 | 31.00 | 35.00 |

## Later AES and AEAD experiment

Start with [NIST AES-128 intermediate states](https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values)
for one block. This exercises fixed-size arrays and byte operations independently
of mode logic. Compare a Vetch subset, the pinned SJCL AES core and a genuine
RustCrypto software path under the same size and test rules. A one-block
match says nothing about authentication.

For authenticated encryption, [CCM](https://csrc.nist.gov/pubs/sp/800/38/c/upd1/final)
would exercise length formatting and CBC-MAC with AES. [GCM](https://csrc.nist.gov/pubs/sp/800/38/d/final)
would add a separate GHASH finite-field model and a browser Web Crypto reference.
Prefer GCM for the cross-engine comparison, CCM for a smaller arithmetic
proof after AES. Use public vector nonces, AAD, ciphertext and tags, including
empty and partial blocks. Require failure with no plaintext returned for
changed tags, AAD or ciphertext. Neither mode was implemented in this spike.
