import TodoDom

open Aeneas.Std TodoMvcModel

namespace TodoActionDispatchEvidence

def dispatchByTag {α : Type} (handle : Action → Result α) (tag : Nat) : Result α :=
  match tag with
  | 0 => handle .Submit
  | 1 => handle .Change
  | 2 => handle .Click
  | 3 => handle .DoubleClick
  | 4 => handle .FocusOut
  | 5 => handle .KeyDown
  | 6 => handle .HashChange
  | _ => .fail .undef

-- The extracted Action observer selects the same original arm even when
-- an arm itself returns an effect or an evaluation failure.
theorem action_dispatch {α : Type} (handle : Action → Result α) (action : Action) :
    dispatchByTag handle (Discriminant.read_discriminant action : U32).val = handle action := by
  cases action <;> rfl

theorem unobserved_tag {α : Type} (handle : Action → Result α) :
    dispatchByTag handle 7 = .fail .undef := rfl

#print axioms action_dispatch
#print axioms unobserved_tag

end TodoActionDispatchEvidence
