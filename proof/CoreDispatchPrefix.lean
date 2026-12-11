import Std

namespace CoreDispatchPrefix

/- Model of the pure constructor and immediate conversion match after public
   arguments have been admitted. The table and closed bodies are checked by
   the executable source witness. No successful handler behavior is assumed. -/
structure Event where
  raw : UInt32

def decode (selection : UInt32 → Option α) (code : UInt32) : Except Unit α :=
  match selection code with
  | none => .error ()
  | some tag => .ok tag

def source (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) : σ :=
  let event := Event.mk handle
  match decode selection code with
  | .error _ => initial
  | .ok tag => run tag event initial

def direct (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) : σ :=
  match selection code with
  | none => initial
  | some tag => run tag ⟨handle⟩ initial

theorem immediate_match_preserves_dispatch
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) :
    source selection run code handle initial = direct selection run code handle initial := by
  unfold source decode direct
  cases selection code <;> rfl

theorem unknown_action_leaves_state
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (code handle : UInt32) (initial : σ) (unknown : selection code = none) :
    direct selection run code handle initial = initial := by
  unfold direct
  rw [unknown]

theorem selected_action_receives_original_handle
    (selection : UInt32 → Option α) (run : α → Event → σ → σ)
    (tag : α) (code handle : UInt32) (initial : σ) (known : selection code = some tag) :
    direct selection run code handle initial = run tag ⟨handle⟩ initial := by
  unfold direct
  rw [known]

#print axioms immediate_match_preserves_dispatch
#print axioms unknown_action_leaves_state
#print axioms selected_action_receives_original_handle

end CoreDispatchPrefix
