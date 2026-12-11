import Std

/- Symbolic private carrier and enumerable own fields of the fresh public value.
   UInt32 models an exact payload; JS Number evaluation, object allocation and
   the connection to the executable Core/Oxc validators are outside this model. -/
namespace CoreOptionalU32

inductive Public where
  | null
  | object (fields : List (String × UInt32))

def encode : Option UInt32 → Sum Unit UInt32
  | none => .inl ()
  | some value => .inr value

def materialize : Sum Unit UInt32 → Public
  | .inl _ => .null
  | .inr value => .object [("value", value)]

def decode : Public → Option (Option UInt32)
  | .null => some none
  | .object [("value", value)] => some (some value)
  | .object _ => none

theorem decode_materialized (value : Option UInt32) :
    decode (materialize (encode value)) = some value := by
  cases value <;> rfl

theorem some_and_none_disjoint (value : UInt32) :
    materialize (encode (some value)) ≠ materialize (encode none) := by
  intro equal
  cases equal

/- A Some edge binds its payload before the ordinary block arguments. The
   None edge uses exactly the ordinary bindings, so a fresh Some-only local
   cannot become initialized at a join with a None predecessor. This model
   assumes the LLBC graph and the checked source binder match those edges. -/
abbrev LoopBindings := List (Nat × UInt32)

def lookupLoopLocal (sourceLocal : Nat) : LoopBindings → Option UInt32
  | [] => none
  | (slot, value) :: tail => if sourceLocal = slot then some value else lookupLoopLocal sourceLocal tail

def optionalLoopEntry (destination : Nat) (explicit : LoopBindings) :
    Option UInt32 → LoopBindings
  | none => explicit
  | some value => (destination, value) :: explicit

theorem some_edge_binds_payload_before_explicit_args
    (destination : Nat) (explicit : LoopBindings) (value : UInt32) :
    lookupLoopLocal destination (optionalLoopEntry destination explicit (some value)) =
      some value := by
  simp [optionalLoopEntry, lookupLoopLocal]

theorem optional_edge_preserves_other_locals (sourceLocal destination : Nat) (other : sourceLocal ≠ destination)
    (explicit : LoopBindings) (matched : Option UInt32) :
    lookupLoopLocal sourceLocal (optionalLoopEntry destination explicit matched) =
      lookupLoopLocal sourceLocal explicit := by
  cases matched <;> simp [optionalLoopEntry, lookupLoopLocal, other]

theorem none_predecessor_leaves_payload_uninitialized (destination : Nat)
    (explicit : LoopBindings) (fresh : lookupLoopLocal destination explicit = none) :
    lookupLoopLocal destination (optionalLoopEntry destination explicit none) = none := fresh

end CoreOptionalU32
#print axioms CoreOptionalU32.decode_materialized
#print axioms CoreOptionalU32.some_and_none_disjoint
#print axioms CoreOptionalU32.some_edge_binds_payload_before_explicit_args
#print axioms CoreOptionalU32.optional_edge_preserves_other_locals
#print axioms CoreOptionalU32.none_predecessor_leaves_payload_uninitialized
