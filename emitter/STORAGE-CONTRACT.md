# Shared record-storage contract

This is the root-owned experimental storage contract. Core validates/interprets
explicit mutable-record operations, the private Oxc backend lowers them, and a
narrow opt-in LLBC path admits flat local records with private calls. Aeneas
mutable-source lowering and public reference signatures remain unadmitted.
Internal Rust storage handles are not a new public JS class/brand requirement.

## Values, identity and access

- Immutable `RecordValue` retains by-value semantics. An explicit snapshot reads
  a storage graph into such a value; snapshotting is not an implicit source Move.
- An opaque record handle identifies one heap node in one storage context, with
  read-only or read/write access. Copies and reborrows keep node identity. Access
  permission is not a Rust uniqueness/noalias proof.
- A projected nested-record handle captures the current child node. Replacing a
  parent field does not retarget an earlier child handle.
- A by-value field write validates the complete incoming value before mutation;
  nested values allocate fresh nodes. Moving/linking an existing record node is
  a separate operation and retains identity. It requires write-capable handles,
  so read-only handles cannot be upgraded by putting them under a mutable parent.
- Opaque context brands prevent using a handle in another store, nominal-layout
  context or pointer profile. The unit's checked profile is authoritative.
- Scalar dereference writes, arbitrary pointers, escaping-reference ABI, reference
  fields, collection storage, destruction and general lifetime/resource parity
  remain separate stages. No source admission follows from this foundation alone.

## Effects and failure

Writes take effect when their instructions execute. Calls share storage, and a
later panic keeps prior writes visible. This requires state-with-error outcomes,
not transaction rollback or writing back only a successful function result.
Operand/place evaluation order and captured handles must be explicit in Core;
frontends cannot infer them from a final reconstructed record alone.

The observed default counter API exposes scalar `update`/`update_mut` wrappers;
local Rust Counter/record methods use internal storage. Separately, the legacy
owned subset admits structurally checked plain record objects and passes them
through. The future public adapter must preserve those interfaces and their
ordered mutation/error behavior. Getter/proxy admission and foreign aliases
require their own evidence; primitive noncoercion checks do not prove that policy.

## Aeneas input requirement

Pinned extraction of a write followed by checked overflow yields a functional
`Result Pair`; the updated mutable argument is returned only on success. In a
multi-argument example an earlier write is reconstructed only in the final
successful tuple, after a later checked operation. Native/legacy probes instead
observe those writes after panic. These are actual extracted/source observations,
not a completed kernel or heap proof.

Aeneas storage lowering therefore needs original LLBC/signature/borrow provenance
or an enriched, separately checked ordered-effect representation. Pure successful
state equality cannot establish the required heap/error observations. Shared Core
should express the ordered effects independently of which frontend supplied them;
unsupported or unjustified reconstruction must remain an explicit admission gap.

## Implementation and verification stages

1. Typed storage API and small alias/error-state model: opaque handles, context
   validation, nested identity, explicit snapshots, typed writes and permissions.
2. Implemented Core handle types/opcodes, whole-unit validator/type facts and interpreter
   storage shared across call frames; keep all existing pure paths unchanged.
3. Implemented private Oxc object-field read/write and conversion helpers built entirely as ASTs,
   with guards matching the chosen public boundary and immediate panic effects.
4. Implemented narrow opt-in LLBC place/borrow/storage lowering for flat owned
   locals/private calls, with fresh native/Core/Oxc/legacy public controls and
   separate private native/Core failure-state evidence; see LLBC-STORAGE.md.
5. Aeneas effect reconstruction with original provenance and source checks.

Each stage must distinguish implemented APIs, prepared integration and admitted
Rust features. Tests and small Lean laws do not prove actual Rust TypeFacts,
source borrow validity, extraction, native JS heap/accessors or printer behavior.
