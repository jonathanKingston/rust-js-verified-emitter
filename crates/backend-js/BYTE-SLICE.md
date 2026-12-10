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
Only light formatting/scope checks have run on this component; compilation and
behavioral/source acceptance await owner coordination and root review. No
benchmark, performance policy or source preservation claim is made.
