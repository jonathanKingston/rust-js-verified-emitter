import Std

/- Model only. Source owner/loan reconstruction, allocation failure, layout
   validation and JavaScript array/Oxc semantics remain outside this file. -/
namespace CoreVectorAppend

def append (limit : Nat) (before : List α) (value : α) : Option (List α) :=
  if before.length < limit then some (before ++ [value]) else none

theorem success_keeps_prefix_and_appends (limit : Nat) (before : List α) (value : α)
    (fits : before.length < limit) :
    append limit before value = some (before ++ [value]) := by
  simp [append, fits]

theorem snapshot_retains_old_value (limit : Nat) (before : List α) (value : α) :
    (before, append limit before value).1 = before := rfl

theorem rejects_full_without_a_result (limit : Nat) (before : List α) (value : α)
    (full : limit ≤ before.length) : append limit before value = none := by
  simp [append, Nat.not_lt_of_ge full]

theorem admitted_source_lengths_fit (length : Nat) (bounded : length ≤ 1024) :
    length < 2 ^ 32 - 1 := by omega

inductive Failure where
  | checkedArithmetic
  | vectorCapacity
  deriving DecidableEq

def appendWithFailure (failure : Failure) (limit : Nat) (before : List α)
    (value : α) : Except Failure (List α) :=
  match append limit before value with
  | some after => .ok after
  | none => .error failure

theorem capacity_mode_preserves_success (limit : Nat) (before : List α) (value : α)
    (fits : before.length < limit) :
    appendWithFailure .vectorCapacity limit before value = .ok (before ++ [value]) := by
  simp [appendWithFailure, success_keeps_prefix_and_appends, fits]

theorem capacity_mode_keeps_distinct_failure (limit : Nat) (before : List α) (value : α)
    (full : limit ≤ before.length) :
    appendWithFailure .vectorCapacity limit before value = .error .vectorCapacity ∧
    appendWithFailure .checkedArithmetic limit before value = .error .checkedArithmetic := by
  simp [appendWithFailure, rejects_full_without_a_result, full]

-- An ordered list of admitted activations. Each item is a completed
-- argument copy or fresh aggregate. The private vector never escapes the
-- sequence. LLBC source and cleanup validation are separate obligations.
def sequence (limit : Nat) (before : List α) : List α → Option (List α)
  | [] => some before
  | value :: rest => (append limit before value).bind fun after => sequence limit after rest

theorem sequence_in_order (limit : Nat) (before items : List α)
    (fits : before.length + items.length ≤ limit) :
    sequence limit before items = some (before ++ items) := by
  induction items generalizing before with
  | nil => simp [sequence]
  | cons value rest ih =>
    simp only [List.length_cons] at fits
    have room : before.length < limit := by omega
    have tail : (before ++ [value]).length + rest.length ≤ limit := by
      simp only [List.length_append, List.length_singleton]
      omega
    simp [sequence, success_keeps_prefix_and_appends limit before value room,
      ih (before ++ [value]) tail]

theorem fresh_return (limit : Nat) (items : List α) (fits : items.length ≤ limit) :
    sequence limit [] items = some items := by
  simpa using sequence_in_order limit [] items (by simpa using fits)

-- A read-only consumer can fail at any item. A successful bounded build
-- followed by an indexed walk agrees with consuming the original rows
-- left-to-right, including short-circuit failure. The source pass must
-- discharge freshness, the traversal guard and the single-owner moves.
def indexedWalk (rows : List α) (step : β → α → Option β) : Nat → Nat → β → Option β
  | 0, _, acc => some acc
  | fuel + 1, i, acc => do
    let row ← rows[i]?
    let next ← step acc row
    indexedWalk rows step fuel (i+1) next

theorem walk_suffix (rows rest : List α) (i : Nat) (step : β → α → Option β) (acc : β)
    (suffix : rows.drop i = rest) :
    indexedWalk rows step rest.length i acc = rest.foldlM step acc := by
  induction rest generalizing i acc with
  | nil => simp [indexedWalk]
  | cons row rest ih =>
    have first : rows[i]? = some row := by
      have h := congrArg (fun l : List α => l[0]?) suffix
      simpa using h
    have tail : rows.drop (i+1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    simp only [List.length_cons, indexedWalk, first, List.foldlM_cons]
    cases h : step acc row with
    | none => simp [h]
    | some next => simpa [h] using ih (i+1) next tail

theorem fresh_observations (limit : Nat) (items : List α) (step : β → α → Option β)
    (acc : β) (fits : items.length ≤ limit) :
    ((sequence limit [] items).bind fun rows => indexedWalk rows step rows.length 0 acc) =
      items.foldlM step acc := by
  rw [fresh_return limit items fits]
  exact walk_suffix items items 0 step acc (by simp)

-- For an already checked parameter map, capture by slot commutes with
-- the ordered push sequence. Repeated occurrences use the same snapshot.
theorem fresh_parameters (limit : Nat) (arg : Fin n → α) (slots : List (Fin n))
    (fits : slots.length ≤ limit) (i : Nat) :
    ((sequence limit [] (slots.map arg)).bind fun rows => rows[i]?) =
      slots[i]?.map arg := by
  rw [fresh_return limit _ (by simpa using fits)]
  simp

-- Core represents an f64 payload by its bits. Checking the projection
-- after append does not require an equality law for floating point.
theorem fresh_encode (limit : Nat) (encode : α → β) (arg : Fin n → α)
    (slots : List (Fin n)) (fits : slots.length ≤ limit) :
    (sequence limit [] (slots.map arg)).map (List.map encode) =
      sequence limit [] (slots.map (encode ∘ arg)) := by
  rw [fresh_return limit _ (by simpa using fits), fresh_return limit _ (by simpa using fits)]
  simp

theorem copied_zero_sign :
    sequence 3 [] ([0x8000000000000000, 0, 0x8000000000000000] : List (BitVec 64)) =
      some [0x8000000000000000, 0, 0x8000000000000000] := by rfl

end CoreVectorAppend

#print axioms CoreVectorAppend.success_keeps_prefix_and_appends
#print axioms CoreVectorAppend.snapshot_retains_old_value
#print axioms CoreVectorAppend.rejects_full_without_a_result
#print axioms CoreVectorAppend.admitted_source_lengths_fit
#print axioms CoreVectorAppend.capacity_mode_preserves_success
#print axioms CoreVectorAppend.capacity_mode_keeps_distinct_failure
#print axioms CoreVectorAppend.sequence_in_order
#print axioms CoreVectorAppend.fresh_return
#print axioms CoreVectorAppend.fresh_parameters
#print axioms CoreVectorAppend.fresh_encode
#print axioms CoreVectorAppend.copied_zero_sign
#print axioms CoreVectorAppend.walk_suffix
#print axioms CoreVectorAppend.fresh_observations
