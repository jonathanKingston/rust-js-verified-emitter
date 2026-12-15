# DuckDuckGo data key compatibility

[The pinned wrapper](https://github.com/duckduckgo/content-scope-scripts/blob/92c0404bf76b41ae4761d261467e965e9e9454e5/injected/src/crypto.js)
calls [the bundled SJCL](https://github.com/duckduckgo/content-scope-scripts/blob/92c0404bf76b41ae4761d261467e965e9e9454e5/injected/lib/sjcl.js).
The [experiment](adapters/content-scope.mjs) implements the synchronous
`getDataKeySync(sessionKey, domainKey, inputData)` interface on public fixtures.
Its only runtime imports are two LLBC modules compiled by Vetch from unmodified
RustCrypto sha2 0.10.9. The adapter is handwritten JavaScript.

* Concatenate the two strings before UTF-8 encoding. Reject lone surrogates
  like the pinned wrapper. Return 64 lowercase hexadecimal digits.
* String inputs use HMAC-SHA-256 on UTF-8 bytes. Vetch's full digest handles
  long keys, the inner hash and the outer hash.
* [Canvas](https://github.com/duckduckgo/content-scope-scripts/blob/92c0404bf76b41ae4761d261467e965e9e9454e5/injected/src/canvas.js)
  and [audio](https://github.com/duckduckgo/content-scope-scripts/blob/92c0404bf76b41ae4761d261467e965e9e9454e5/injected/src/features/fingerprinting-audio.js)
  also supply numeric checksums. The wrapper passes them directly to a bit
  array API. The number becomes a buffered word, its missing length makes
  the bit count NaN, and the upper bits can encode partial-word metadata.
  Treating the number as its decimal spelling changes the output.
  The LLBC compressor processes the inner key block. A JS routine handles
  the nonstandard tail, including signed coercions and fractional values.
  The outer digest uses the same LLBC module as the string path. Numeric
  inputs are limited to finite values of magnitude at most 2^53 − 1.

## Run without the experimental frontend

After installing the [prerequisites](README.md#reproduce), run from this
directory. The second file keeps its existing benchmark name. Building it
independently with the fixed-array LLBC config produced identical bytes.

```sh
src=../rustcrypto-sha256
bash ../../tools/compile_crate.sh "$BUNDLE" "$src" "$src/digest.json" out/llbc.mjs
bash ../../tools/compile_crate.sh "$BUNDLE" "$src" "$src/bindings.json" out/direct.blocks.mjs
node check-content-scope.mjs --fetch
node check-content-scope.mjs
```

Only `--fetch` downloads the two reference files. The test checks their
SHA-256 hashes before bundling. The reference stays in ignored output.
The second invocation runs offline. No page or extension integration is required.

```js
import { getDataKeySync } from './adapters/content-scope.mjs';
getDataKeySync('test', 'example.org', 1);
// a2fe3927393b707d5bc90abe242089dbaf755e29e5d9d3c1417e22fa965ad3dd
```

## Measurements

Node and Chromium each matched 480 public cases including padding edges,
UTF-8, long keys and fractions. String cases also matched Node HMAC.
Node checked 4,001 extra numeric cases against the pinned implementation.
Malformed strings and the bounded numeric input contract have rejection tests.

[Warm medians](content-scope-results.json) in µs on one M1 Max. Each trial
made 500 calls with the public key parts above. Order reversed between trials,
with one warm-up and seven measured trials. Both bundles were minified.

| Engine | Data | Pinned SJCL wrapper | Vetch adapter |
| --- | --- | ---: | ---: |
| Node | `"test"` | 11.46 | 61.74 |
| Node | 12345 | 10.91 | 75.91 |
| Node | 0.03125 | 10.25 | 70.38 |
| Chromium | `"test"` | 10.60 | 54.60 |
| Chromium | 12345 | 10.60 | 64.20 |
| Chromium | 0.03125 | 9.40 | 61.40 |

Minified JS bytes (raw / gzip-9 / Brotli-11) including all imports were
5,678 / 2,304 / 2,121 for the pinned wrapper and 48,396 / 16,012 / 12,306
for the adapter. The latter ships two compiler outputs with overlapping
compression code. These are lab measurements. The tests provide no formal
equivalence, security or side-channel guarantees. No DuckDuckGo files changed.
