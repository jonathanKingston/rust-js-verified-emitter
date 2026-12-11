namespace LlbcMixedStorage

/-- The interface supplies values to a fresh private storage suffix. -/
inductive Input where
  | bool (value : Bool)
  | word (value : Nat)
  | record (fields : List Input)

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

def joinLive (left right : Bool) : Bool := left && right

theorem join_retains_only_live (left right : Bool) :
    joinLive left right = true → left = true ∧ right = true := by
  cases left <;> cases right <;> decide

def takeOwned {α : Type} (source : Option α) : Option (Option α × α) :=
  source.map fun value => (none, value)

theorem transfer_retires_source {α : Type} (value : α) :
    takeOwned (some value) = some (none, value) := rfl

theorem missing_source_cannot_transfer {α : Type} :
    takeOwned (none : Option α) = none := rfl

#print axioms join_retains_only_live
#print axioms transfer_retires_source
#print axioms missing_source_cannot_transfer
#print axioms preserves_prelude_failure
#print axioms passes_inputs_in_order

end LlbcMixedStorage
