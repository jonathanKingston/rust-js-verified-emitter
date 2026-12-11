import Std

namespace LlbcProjectedVectorAppend

/-- Source preparation can fail before a pending two-phase append changes storage. -/
def activate (before : List α) (prepared : Except Nat α) :
    List α × Except Nat Unit :=
  match prepared with
  | .error reason => (before, .error reason)
  | .ok element => (before ++ [element], .ok ())

theorem first_failure_leaves_storage (before : List α) (reason : Nat) :
    activate before (.error reason) = (before, .error reason) := rfl

theorem success_writes_only_the_vector (sibling : β) (before : List α) (element : α) :
    (sibling, activate before (.ok element)) =
      (sibling, (before ++ [element], .ok ())) := rfl

#print axioms first_failure_leaves_storage
#print axioms success_writes_only_the_vector

/- This normal-edge model assumes the source inventory is correct and each
   admitted ordinary call preserves the vector. Allocation and the LLBC
   source/host refinements are separate obligations. -/
inductive Observation where
  | preserves
  | appends
  | stops

def lengthAfter : Nat → List Observation → Option Nat
  | length, [] => some length
  | length, .preserves :: rest => lengthAfter length rest
  | length, .appends :: rest => lengthAfter (length + 1) rest
  | _, .stops :: _ => none

def appends : List Observation → Nat
  | [] => 0
  | .appends :: rest => 1 + appends rest
  | _ :: rest => appends rest

theorem lengthAfter_counts_appends {initial final : Nat} {observations : List Observation}
    (success : lengthAfter initial observations = some final) :
    final = initial + appends observations := by
  induction observations generalizing initial with
  | nil => simpa [lengthAfter, appends] using success.symm
  | cons head tail ih =>
    cases head with
    | preserves => simpa [lengthAfter, appends] using ih success
    | appends =>
      have length := ih success
      simp only [appends]
      omega
    | stops => simp [lengthAfter] at success

theorem fresh_bounded_length_is_below_u32_max {final : Nat} {observations : List Observation}
    (success : lengthAfter 0 observations = some final)
    (bound : appends observations ≤ 256) : final < 4294967295 := by
  have length := lengthAfter_counts_appends success
  omega

#print axioms lengthAfter_counts_appends
#print axioms fresh_bounded_length_is_below_u32_max

end LlbcProjectedVectorAppend
