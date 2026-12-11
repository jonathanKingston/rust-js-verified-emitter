# Private record storage through Oxc

This stage lowers the existing validated Core record-storage operations to the
restricted Oxc builders. It does not admit Rust references in either frontend or
introduce a public reference ABI. Existing units without storage allocate no new
helper symbols, preserving their generated output.

Private handles are dense JavaScript arrays. A read-only handle aliases the same
array as a writable handle: read-only is a static capability, not a promise of
exclusive access. Sharing therefore neither copies nor freezes. Projecting a
child captures its current array; replacing that field later does not retarget
the captured handle. Linking installs an existing child handle by identity.

Allocation and snapshots recursively copy every by-value record occurrence.
Writing a by-value child copies it as well. Two fields initialized from the same
immutable value must become separate mutable children. Scalar fields preserve
the canonical unsigned representation, including large usize BigInts and Number
negative zero. Private calls and simultaneous CFG edge transfers retain handle
identity. Statements execute in Core order; writes before a later failure remain
writes, while a failed checked scalar calculation cannot perform its subsequent
write. Public direct reference parameters/results remain rejected.

## Evidence and limits

The handbuilt Core tests compare interpreter results with generated Node modules
for scalar lanes, snapshot isolation, deep copies, child capture, links, private
calls, loops and simultaneous handle swaps. They also test overflow, negative
zero, Boolean/Unit fields, special public object keys and input noncoercion.
The browser fixture adds the same snapshot/alias checks for u8, u32, usize32 and
usize64; these are synthetic diagnostics, not extracted Rust evidence or timings.
The normal full gate retains its existing Lean and browser checks.

No new Lean preservation theorem is claimed. The reused CoreRecordStorage and
CoreStorageEffects models establish general handle/action/type laws. Connecting
those laws to actual Core TypeFacts, array allocation and aliasing, deep-copy
helper emission, native JavaScript execution and Oxc printing remains open.
Frontend borrow provenance, lifetimes, scalar-cell references, source moves/drop,
public mutable-reference behavior and mutation observability after errors need
separate admission and validation work.
