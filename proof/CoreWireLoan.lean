namespace CoreWireLoan

/-- The borrow and dereference reborrow retain the identity selected by Some. -/
def alias (token : Nat) : Nat := token

theorem shared_reborrow_identity (token : Nat) : alias (alias token) = token := rfl

def readVersion (enabled : Nat → Except Nat Bool) (version : Nat → Except Nat Nat)
    (token : Nat) : Except Nat Nat := do
  if ← enabled (alias (alias token)) then
    version (alias token)
  else
    pure 0

theorem version_skipped_when_disabled
    (enabled : Nat → Except Nat Bool) (version : Nat → Except Nat Nat)
    (token : Nat) (h : enabled token = .ok false) :
    readVersion enabled version token = .ok 0 := by
  simp only [readVersion, alias, h]
  rfl

theorem private_call_observes_original_identity {α : Type} (callee : Nat → α)
    (token : Nat) : callee (alias (alias token)) = callee token := rfl

#print axioms private_call_observes_original_identity

def retire (owner : Nat) (loan : Option Nat) : Option Nat :=
  if loan = some owner then none else loan

theorem retire_reborrow (owner : Nat) : retire owner (some (alias (alias owner))) = none := by
  simp [retire, alias]

theorem retire_preserves_other_loan (owner other : Nat) (h : other ≠ owner) :
    retire owner (some other) = some other := by
  simp [retire, h]

#print axioms retire_reborrow
#print axioms retire_preserves_other_loan
#print axioms shared_reborrow_identity
#print axioms version_skipped_when_disabled

end CoreWireLoan
