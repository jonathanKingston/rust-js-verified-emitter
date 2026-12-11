namespace CoreWireDrop

inductive OwnedDropShape where
  | trivial
  | text
  | vector (element : OwnedDropShape)
  | product (field : OwnedDropShape)

-- The projection forgets allocation bookkeeping. The source witness separately
-- checks standard allocation-only glue and excludes user-defined effects.
def visibleRelease : OwnedDropShape → List Nat
  | .trivial | .text => []
  | .vector element | .product element => visibleRelease element

theorem allocation_release_silent (shape : OwnedDropShape) :
    visibleRelease shape = [] := by
  induction shape <;> simp_all [visibleRelease]

def finish {α : Type} (outcome : Except Nat α) (_release : List Nat) : Except Nat α :=
  outcome

theorem release_preserves_outcome {α : Type} (outcome : Except Nat α)
    (shape : OwnedDropShape) :
    finish outcome (visibleRelease shape) = outcome := rfl

theorem release_preserves_trace (trace : List Nat) (shape : OwnedDropShape) :
    trace ++ visibleRelease shape = trace := by
  rw [allocation_release_silent, List.append_nil]

#print axioms allocation_release_silent
#print axioms release_preserves_outcome
#print axioms release_preserves_trace

end CoreWireDrop
