# Scanner byte-view backend preparation

This component consumes root-owned Core commit `907f15b` for the existing
scanner workload. It adds no Core or frontend semantics. The public parameter
guard is exactly P's `instanceof Uint8Array` plus ordinary `length > u32::MAX`
policy, throwing `TypeError("Expected a Rust byte slice")`. It preserves offset
views/Buffer, ordinary native Proxy errors and prototype-only objects with own
length0. It performs no view copy, brand strengthening or new shared/resizable/
detached-buffer rejection. It reads the passed view's ordinary length.

The restricted AST exposes only a fixed length member, closed guard and a
checked byte-index binding. NumericIndex remains opaque and module-owned.
The index expression runs once; invalid primitive types/fractions/negative or
out-of-bounds values throw the fixed Rust panic without coercing an index.
Remaining BigInts compare at full width against an ordinary safe byte-view
length before Number conversion or indexed read. The check and read are adjacent
in Core lowering, with an immutable SSA slice symbol. The caller must retain
that same target binding between a token check/use; tokens do not certify view
shape or a native brand. P's guard is not a property-integrity proof.

The existing canonical public usize64 ABI is unchanged: small BigInt arguments
may normalize exactly to safe Number before entering a kernel. This is distinct
from a lossy wide conversion; the ByteGet operation checks any remaining wide
BigInt before conversion/read. Ordinary scanner u32→usize indices stay Numbers.

Length returns Number for both profiles under the u32 public-view cap. Private
Copy/calls carry the same view. Public ByteSlice results are refused; Core and
backend record-layout restrictions exclude slice fields/nested escape routes.
ByteSlice aggregate literals remain forbidden by Core. Existing arithmetic and
the dedicated checked-u32-add API retain their restrictions.

Prepared tests are handbuilt Core and native-JavaScript AST/backend controls,
not extracted scanner output. They cover both profiles, full-width bounds,
noncoercion, ownership/scope, view identity, ordinary policy cases and error/
read/RHS ordering. Core's immutable Arc byte model and live JavaScript views
are not a completed representation/alias/heap/source/TypeFact/Oxc bridge.
The original component preparation began with light formatting/scope checks.
Subsequent backend tests, strict lint and the actual-scanner consumer acceptance
are separately attributed in BYTE-SLICE-ACCEPTANCE.json; the foundation-only
emitter and fifteen-model checks are also recorded there. No benchmark or
completed source-preservation claim is made.

## Dominating-bound reuse

A conservative backwards search follows only unique predecessor edges, copies
and exact U32-to-usize identity widenings. It requires the completed true edge
of an unsigned `index < ByteSliceLength(sameView)` comparison, corresponding
simultaneous parameter transfers, and no intervening unsupported effect. Joins,
cycles, changed operands/views, calls, extra length observations, wide-index
origins and unproved cases keep the original checked operation.

A successful search uses the existing opaque static-cap checked index, then
reads the same view. It introduces no unchecked Core operation or AST escape
hatch. The strict static cap follows from `index < length < 2^32`. This removes
an extra ordinary `length` observation in the actual scanner. Eight observed
changing-length controls now agree with production; this is not a proof covering
all native JS/exotic objects or the actual backwards analysis.

The immediate consumer is the unchanged scanner in a separate LLBC frontend PR.
This foundation does not admit slice Rust source through either frontend. Its
focused acceptance includes all-byte reads, both explicit pointer profiles,
strict public guards and output restrictions, fallback conditions and private
view identity/effect order. Compiler implementation uses Rust/Oxc; the two new
Lean modules state small conditional models, with actual compiler/representation
preservation bridges remaining open. The complete combined Linux gate is a
merge requirement in addition to those focused results.
