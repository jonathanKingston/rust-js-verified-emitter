namespace CoreVacantSlots

/-- One source value transferred to its destination; the old slot is vacant. -/
def transfer (value : Option α) : Option α × Option α :=
  (none, value)

def clean (drop : α → StateM Nat Unit) (slot : Option α) : StateM Nat Unit :=
  match slot with
  | some value => drop value
  | none => pure ()

theorem move_preserves_payload (payload : α) :
    (transfer (some payload)).2 = some payload := rfl

theorem moved_slot_preserves_cleanup_state (payload : α) (drop : α → StateM Nat Unit)
    (state : Nat) : clean drop (transfer (some payload)).1 state = ((), state) := rfl

theorem empty_arm_preserves_cleanup_state (drop : α → StateM Nat Unit) (state : Nat) :
    clean drop none state = ((), state) := rfl

#print axioms move_preserves_payload
#print axioms moved_slot_preserves_cleanup_state
#print axioms empty_arm_preserves_cleanup_state

end CoreVacantSlots
