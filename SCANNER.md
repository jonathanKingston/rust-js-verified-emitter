# Streaming Markdown heading marker scanner

The scanner counts unindented single-hash heading markers that begin with
`# ` at the start of an LF-delimited line. It carries the count and a three-value
phase across chunks. Phase `0` is the start of a line, `1` is immediately after a
line-start hash, and `2` is the rest of the line. Start the stream at phase 0
with count 0. The subset operates on bytes and treats Markdown constructs such
as fences and indentation as ordinary input bytes.

`dist/scanner.mjs` exports `scan(chunk, phase, headings)` and returns
`{ phase, headings }`. Pass a `Uint8Array` and feed the returned state into the
next call. The scanner borrows the chunk for the call without copying it. The
JavaScript contract assumes a genuine typed array whose contents and length
remain stable during that call. Chunks and offsets are limited to `u32`; adding
a heading past the maximum throws the same generic Rust panic as the counter.

## Emitted output

The regular build emits the scanner directly from Charon LLBC. The scanner's
bindings request source local names where safe and eliminate local copies and
immediate temporary assignments within a block. The output still has the
checked arithmetic and indexing calls, the loop labels needed by JavaScript
`switch`, and explicit scalar input guards. In the generated code, the
heading increment reads:

```js
case 32: {
  v16 = phase === 1;
  if (v16) {
    headings = $add(headings, 1);
  }
  break;
}
```

| Unminified JavaScript | Raw bytes | Gzip bytes |
| --- | ---: | ---: |
| Default scanner emission | 1,621 | 688 |
| Readable scanner emission | 1,412 | 602 |
| Readable scanner plus the shared scalar module | 1,886 | 726 |
| Handwritten scanner with input and overflow checks | 698 | 328 |

The combined gzip figure compresses the two source files together as a size
comparison. See [the handwritten reference](tools/scanner_reference.mjs) for
the natural JavaScript implementation. The full verification suite prints
these measurements, checks that readable emission is smaller than the default
output, and caps the scanner and runtime together at 2 KiB raw.

## Proof and comparison

The build feeds the same scanner LLBC to Aeneas and the emitter.
`proof/ScannerBounds.lean` proves the Rust model terminates normally and
returns a phase in `0..=2` given a valid input phase and enough room for up to
one heading per byte. Its loop invariant bounds the offset and the sum of the
headings already counted and the remaining bytes. The remaining byte count
strictly decreases on each continuation.

The JavaScript tests compare native Rust, both emitter modes, and the
handwritten reference across 151 chunkings. They exercise empty chunks,
splits between `#` and space, UTF-8 split within a character, initial state,
overflow, and a standalone checked index fixture. TypeScript checks the
slice input and scalar-record result declarations. The proof above applies to
the Aeneas model. The emitted loop and the readability pass are covered by the
differential tests.
