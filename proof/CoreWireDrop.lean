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

-- Model the admitted terminal projection *after* the public guard. A
-- successful observation is a receiver token or the checked final word.
-- The source checker fixes each field and the concrete layout. This model
-- does not prove the JS guard, the LLBC matcher or the host contract.
abbrev Observation := Nat → Nat → Except Nat Nat

def sourcePath (read : Observation) (receiver : Nat) :
    List Nat → Except Nat Nat × List (Nat × Nat)
  | [] => (.ok receiver, [])
  | field :: path =>
    match read receiver field with
    | .error reason => (.error reason, [(receiver, field)])
    | .ok child =>
      let rest := sourcePath read child path
      (rest.1, (receiver, field) :: rest.2)

def executeReads (read : Observation) (receiver : Nat)
    (prior : List (Nat × Nat)) : List Nat → Except Nat Nat × List (Nat × Nat)
  | [] => (.ok receiver, prior)
  | field :: path =>
    let trace := prior ++ [(receiver, field)]
    match read receiver field with
    | .error reason => (.error reason, trace)
    | .ok child => executeReads read child trace path

theorem terminal_projection_order (read : Observation) (receiver : Nat)
    (prior : List (Nat × Nat)) (path : List Nat) :
    executeReads read receiver prior path =
      ((sourcePath read receiver path).1, prior ++ (sourcePath read receiver path).2) := by
  induction path generalizing receiver prior with
  | nil => simp [executeReads, sourcePath]
  | cons field path ih =>
    cases h : read receiver field with
    | error reason => simp [executeReads, sourcePath, h]
    | ok child => simp [executeReads, sourcePath, h, ih]

theorem consumed_projection_release (read : Observation) (receiver : Nat)
    (path : List Nat) (last : Nat) (fields : List OwnedDropShape) :
    let source := sourcePath read receiver (path ++ [last])
    (executeReads read receiver [] (path ++ [last]), ([] : List Nat)) =
      ((finish source.1 (visibleReleases fields), source.2), visibleReleases fields) := by
  simp [terminal_projection_order, finish, generated_release_sequence_is_silent]

theorem terminal_read_failure_stops (read : Observation) (receiver field reason : Nat)
    (prior : List (Nat × Nat)) (rest : List Nat) (h : read receiver field = .error reason) :
    executeReads read receiver prior (field :: rest) =
      (.error reason, prior ++ [(receiver, field)]) := by
  simp [executeReads, h]

#print axioms terminal_projection_order
#print axioms consumed_projection_release
#print axioms terminal_read_failure_stops

end CoreWireDrop
