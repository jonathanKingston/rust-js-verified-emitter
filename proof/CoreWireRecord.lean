namespace CoreWireRecord

/-- The Some branch reads the same host identity twice. The second observation
    can depend on state left by the first observation. -/
def readTwice (read : Nat → Nat → Except Nat (Nat × Nat))
    (token : Option Nat) (state : Nat) : Except Nat Nat :=
  match token with
  | none => .ok 0
  | some identity => do
    let (afterRead, _) ← read identity state
    let (_, result) ← read identity afterRead
    pure result

theorem absent_skips_reads (read : Nat → Nat → Except Nat (Nat × Nat)) (state : Nat) :
    readTwice read none state = .ok 0 := rfl

theorem some_reuses_identity_but_not_observation :
    readTwice (fun identity state => .ok (state + 1, identity + state)) (some 19) 3
      = .ok 23 := rfl

theorem first_error_stops (read : Nat → Nat → Except Nat (Nat × Nat))
    (identity state cause : Nat) (h : read identity state = .error cause) :
    readTwice read (some identity) state = .error cause := by
  simp only [readTwice, h]
  rfl

#print axioms absent_skips_reads
#print axioms some_reuses_identity_but_not_observation
#print axioms first_error_stops

end CoreWireRecord
