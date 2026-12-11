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

end LlbcProjectedVectorAppend
