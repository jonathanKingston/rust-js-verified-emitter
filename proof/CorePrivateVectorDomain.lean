import Std

namespace CorePrivateVectorDomain

-- Closed owned lanes can create an empty vector, successfully append, or
-- transfer an existing value. Host-produced wire observations are separate.
inductive History (cap : Nat) : Nat → Prop
  | empty : History cap 0
  | append : History cap length → length < cap → History cap (length + 1)
  | transfer : History cap length → History cap length

theorem lengthDoesNotExceedCap (history : History cap length) : length ≤ cap := by
  induction history with
  | empty => exact Nat.zero_le cap
  | append _ room _ => exact room
  | transfer _ bounded => exact bounded

end CorePrivateVectorDomain

#print axioms CorePrivateVectorDomain.lengthDoesNotExceedCap
