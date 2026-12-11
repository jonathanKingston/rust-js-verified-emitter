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

end CoreOptionalU32
#print axioms CoreOptionalU32.decode_materialized
#print axioms CoreOptionalU32.some_and_none_disjoint
