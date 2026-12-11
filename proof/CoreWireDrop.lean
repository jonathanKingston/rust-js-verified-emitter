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

def retireFailedOwner (occupied borrowed : Bool) (failure : Nat)
    (trace : List Nat) (shape : OwnedDropShape) : Option (Nat × List Nat) :=
  if occupied && !borrowed then some (failure, trace ++ visibleRelease shape) else none

theorem private_retirement_rethrows_same_failure (failure : Nat)
    (trace : List Nat) (shape : OwnedDropShape) :
    retireFailedOwner true false failure trace shape = some (failure, trace) := by
  simp [retireFailedOwner, allocation_release_silent]

theorem borrowed_owner_cannot_be_retired (occupied : Bool) (failure : Nat)
    (trace : List Nat) (shape : OwnedDropShape) :
    retireFailedOwner occupied true failure trace shape = none := by
  simp [retireFailedOwner]

def visibleReleases : List OwnedDropShape → List Nat
  | [] => []
  | field :: rest => visibleRelease field ++ visibleReleases rest

theorem generated_release_sequence_is_silent (fields : List OwnedDropShape) :
    visibleReleases fields = [] := by
  induction fields with
  | nil => rfl
  | cons head tail ih => simp [visibleReleases, allocation_release_silent, ih]

theorem generated_release_sequence_retains_original_failure (fields : List OwnedDropShape)
    (failure : Nat) (prior : List Nat) :
    (finish (α := Unit) (.error failure) (visibleReleases fields), prior ++ visibleReleases fields)
        = (.error failure, prior) := by
  simp [finish, generated_release_sequence_is_silent]

#print axioms generated_release_sequence_is_silent
#print axioms generated_release_sequence_retains_original_failure
#print axioms private_retirement_rethrows_same_failure
#print axioms borrowed_owner_cannot_be_retired
#print axioms allocation_release_silent
#print axioms release_preserves_outcome
#print axioms release_preserves_trace

end CoreWireDrop
