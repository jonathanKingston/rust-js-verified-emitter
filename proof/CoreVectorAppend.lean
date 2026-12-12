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

end CoreVectorAppend

#print axioms CoreVectorAppend.success_keeps_prefix_and_appends
#print axioms CoreVectorAppend.snapshot_retains_old_value
#print axioms CoreVectorAppend.rejects_full_without_a_result
#print axioms CoreVectorAppend.admitted_source_lengths_fit
#print axioms CoreVectorAppend.capacity_mode_preserves_success
#print axioms CoreVectorAppend.capacity_mode_keeps_distinct_failure
#print axioms CoreVectorAppend.sequence_in_order
#print axioms CoreVectorAppend.fresh_return
