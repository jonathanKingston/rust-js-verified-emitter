namespace LlbcClosedTextCall

/-- The model passes the same immutable content and returns an owned outcome. -/
def run {α : Type} (callee : String → Except Nat α)
    (value : String) (_sourceRegion _callRegion : Nat) : Except Nat α :=
  callee value

theorem content_ignores_region_ids {α : Type} (callee : String → Except Nat α)
    (value : String) (sourceRegion callRegion : Nat) :
    run callee value sourceRegion callRegion = callee value := rfl

theorem failure_identity_ignores_region_ids {α : Type} (value : String)
    (sourceRegion callRegion cause : Nat) :
    run (fun _ => (.error cause : Except Nat α)) value sourceRegion callRegion = .error cause := rfl

#print axioms content_ignores_region_ids
#print axioms failure_identity_ignores_region_ids

-- An initialized standard String owns its content until it is moved
-- or dropped. Count live drops, not conditional release instructions.
def moveWhen (selected : Bool) (value : String) : Option String × Option String :=
  if selected then (some value, none) else (none, some value)

def finish (state : Option String × Option String) : Option String × Nat :=
  (state.1, if state.2.isSome then 1 else 0)

theorem transfer_selected (s : String) :
    finish (moveWhen true s) = (some s, 0) := by rfl

theorem release_unselected (s : String) :
    finish (moveWhen false s) = (none, 1) := by rfl

theorem conditional_move (s : String) (condition polarity : Bool) :
    finish (moveWhen (condition == polarity) s) =
      (if condition = polarity then (some s, 0) else (none, 1)) := by
  cases condition <;> cases polarity <;> rfl

theorem empty_kept : (finish (moveWhen true "")).1 = some "" := by rfl

#print axioms transfer_selected
#print axioms release_unselected
#print axioms conditional_move
#print axioms empty_kept
end LlbcClosedTextCall
