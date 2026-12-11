import Std

namespace LlbcReadonlyOptionalHost

-- The external transition is evaluated once. The result constructor only
-- interprets its checked u32 value and leaves the host state alone.
def wrap (raw : UInt32) : Option UInt32 :=
  if raw = 0 then none else some raw

def run (host : State → UInt32 → State × Except Error UInt32)
    (state : State) (receiver : UInt32) : State × Except Error (Option UInt32) :=
  let (after, outcome) := host state receiver
  (after, outcome.map wrap)

theorem host_state (host : State → UInt32 → State × Except Error UInt32)
    (state : State) (receiver : UInt32) :
    (run host state receiver).1 = (host state receiver).1 := rfl

theorem host_failure (host : State → UInt32 → State × Except Error UInt32)
    (state after : State) (receiver : UInt32) (error : Error)
    (observed : host state receiver = (after, .error error)) :
    run host state receiver = (after, .error error) := by
  unfold run
  rw [observed]
  rfl

theorem zero_is_none (raw : UInt32) (observed : raw = 0) :
    wrap raw = none := ite_eq_left observed

theorem nonzero_preserves_returned_word (raw : UInt32) (observed : raw ≠ 0) :
    wrap raw = some raw := ite_eq_right observed

end LlbcReadonlyOptionalHost

#print axioms LlbcReadonlyOptionalHost.host_state
#print axioms LlbcReadonlyOptionalHost.host_failure
#print axioms LlbcReadonlyOptionalHost.zero_is_none
#print axioms LlbcReadonlyOptionalHost.nonzero_preserves_returned_word
