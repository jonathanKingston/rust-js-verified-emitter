import Std

namespace LlbcReadonlyFieldText

-- Each selected host call sees the field contents at its own position.
-- Storage admission must establish that these reads equal the borrowed view.
def run (read : Nat → String) (index : Nat)
    (calls : List (String → Except Error Unit)) : Except Error Unit :=
  match calls with
  | [] => .ok ()
  | observe :: rest =>
      match observe (read index) with
      | .error failure => .error failure
      | .ok () => run read (index + 1) rest

theorem stable_view_refinement (read : Nat → String) (captured : String)
    (stable : ∀ i, read i = captured) (index : Nat)
    (calls : List (String → Except Error Unit)) :
    run read index calls = run (fun _ => captured) index calls := by
  induction calls generalizing index with
  | nil => rfl
  | cons observe rest ih =>
    simp only [run, stable]
    cases observe captured with
    | error failure => rfl
    | ok success => exact ih (index + 1)

theorem propagate_first_failure (read : Nat → String) (index : Nat)
    (observe : String → Except Error Unit) (suffix : List (String → Except Error Unit))
    (failure : Error) (throws : observe (read index) = .error failure) :
    run read index (observe :: suffix) = .error failure := by
  simp only [run, throws]

end LlbcReadonlyFieldText

#print axioms LlbcReadonlyFieldText.stable_view_refinement
#print axioms LlbcReadonlyFieldText.propagate_first_failure
