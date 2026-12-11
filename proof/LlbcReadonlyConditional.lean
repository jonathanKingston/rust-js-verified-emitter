import Std

namespace LlbcReadonlyConditional

-- The invariant supplied by storage admission is that the branch borrows
-- the same state, with no writes or overlapping live capability.
def run (save : Bool) (state : State) (observe : State → Except Error Unit)
    (suffix : State → Except Error Result) : Except Error Result :=
  if save then
    match observe state with
    | .error failure => .error failure
    | .ok () => suffix state
  else suffix state

theorem false_skips_branch (state : State) (observe : State → Except Error Unit)
    (suffix : State → Except Error Result) :
    run false state observe suffix = suffix state := rfl

theorem true_success_keeps_inherited_state
    (state : State) (observe : State → Except Error Unit)
    (suffix : State → Except Error Result) (success : observe state = .ok ()) :
    run true state observe suffix = suffix state := by
  change (match observe state with
    | .error failure => .error failure
    | .ok () => suffix state) = suffix state
  rw [success]

theorem true_failure_skips_suffix
    (state : State) (observe : State → Except Error Unit)
    (suffix : State → Except Error Result) (failure : Error)
    (failed : observe state = .error failure) :
    run true state observe suffix = .error failure := by
  change (match observe state with
    | .error failure => .error failure
    | .ok () => suffix state) = (Except.error failure : Except Error Result)
  rw [failed]

end LlbcReadonlyConditional

#print axioms LlbcReadonlyConditional.false_skips_branch
#print axioms LlbcReadonlyConditional.true_success_keeps_inherited_state
#print axioms LlbcReadonlyConditional.true_failure_skips_suffix
