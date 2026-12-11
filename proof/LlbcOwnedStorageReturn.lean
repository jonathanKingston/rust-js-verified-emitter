/- This small model separates the current owned value and the remaining loans.
   It treats snapshotting as reading an immutable value. The Rust source
   witness, mutable heap, and printed JavaScript are outside the model. -/
namespace LlbcOwnedStorageReturn

def finish {α : Type} : Option α → Nat → Option α → Option (Option α × α)
  | some current, 0, none => some (none, current)
  | _, _, _ => none

theorem returns_current_and_retires_source {α : Type} (current : α) :
    finish (some current) 0 none = some (none, current) := rfl

theorem refuses_live_loan {α : Type} (current : α) (otherLoans : Nat) :
    finish (some current) (otherLoans + 1) none = none := rfl

theorem refuses_missing_owner {α : Type} :
    finish (none : Option α) 0 none = none := rfl

theorem refuses_occupied_return {α : Type} (current previous : α) :
    finish (some current) 0 (some previous) = none := rfl

end LlbcOwnedStorageReturn
#print axioms LlbcOwnedStorageReturn.returns_current_and_retires_source
#print axioms LlbcOwnedStorageReturn.refuses_live_loan
#print axioms LlbcOwnedStorageReturn.refuses_missing_owner
#print axioms LlbcOwnedStorageReturn.refuses_occupied_return
