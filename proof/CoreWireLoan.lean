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
#print axioms shared_reborrow_identity
#print axioms version_skipped_when_disabled

end CoreWireLoan
