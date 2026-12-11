namespace CoreWireVector

def checkedRead (length index : Nat) (read : Nat → Except Nat Nat) : Except Nat Nat :=
  if length ≤ index then .error 0 else read index

def afterPriorLength (_previous current index : Nat)
    (read : Nat → Except Nat Nat) : Except Nat Nat :=
  checkedRead current index read

theorem fresh_bound (previous current index : Nat) (read : Nat → Except Nat Nat)
    (h : current ≤ index) :
    afterPriorLength previous current index read = .error 0 := by
  simp [afterPriorLength, checkedRead, h]

theorem preserve_full_index (length index : Nat) (read : Nat → Except Nat Nat)
    (h : index < length) : checkedRead length index read = read index := by
  simp [checkedRead, Nat.not_le.mpr h]

#print axioms fresh_bound
#print axioms preserve_full_index

end CoreWireVector
