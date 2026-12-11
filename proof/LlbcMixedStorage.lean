namespace LlbcMixedStorage

/-- The interface supplies values to a fresh private storage suffix. -/
inductive Input where
  | bool (value : Bool)
  | word (value : Nat)

/-- A host failure skips every effect of the suffix. -/
def run {α : Type} (prelude : Except Nat (List Input))
    (suffix : List Input → Except Nat α) : Except Nat α :=
  match prelude with
  | .ok inputs => suffix inputs
  | .error cause => .error cause

theorem preserves_prelude_failure {α : Type} (cause : Nat)
    (suffix : List Input → Except Nat α) :
    run (.error cause) suffix = .error cause := rfl

theorem passes_inputs_in_order {α : Type} (inputs : List Input)
    (suffix : List Input → Except Nat α) :
    run (.ok inputs) suffix = suffix inputs := rfl

#print axioms preserves_prelude_failure
#print axioms passes_inputs_in_order

end LlbcMixedStorage
