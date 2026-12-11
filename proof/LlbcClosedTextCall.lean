namespace LlbcClosedTextCall

/-- The model passes the same immutable content and returns an owned outcome. -/
def run {α : Type} (callee : String → Except Nat α)
    (value : String) (_sourceRegion _callRegion : Nat) : Except Nat α :=
  callee value

theorem content_ignores_region_ids {α : Type} (callee : String → Except Nat α)
    (value : String) (sourceRegion callRegion : Nat) :
    run callee value sourceRegion callRegion = callee value := rfl

theorem failure_identity_ignores_region_ids {α : Type} (value : String)
    (sourceRegion callRegion cause : Nat) :
    run (fun _ => (.error cause : Except Nat α)) value sourceRegion callRegion = .error cause := rfl

#print axioms content_ignores_region_ids
#print axioms failure_identity_ignores_region_ids

end LlbcClosedTextCall
