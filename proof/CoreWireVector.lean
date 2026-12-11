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

/- A narrow ordered length observation. The host contract, source cleanup,
   nominal/lifetime reconstruction, and Core/Oxc bridges are separate. -/
def observeLength (field : Except Nat Nat) (length : Nat → Except Nat Nat) :
    Except Nat Nat := field.bind length

theorem field_error_skips_length (error : Nat) (length : Nat → Except Nat Nat) :
    observeLength (.error error) length = .error error := rfl

theorem length_error_stays_ordered (token error : Nat) (length : Nat → Except Nat Nat)
    (fails : length token = .error error) :
    observeLength (.ok token) length = .error error := fails

theorem two_length_observations_can_differ (token first second : Nat) :
    (observeLength (.ok token) (fun _ => .ok first),
      observeLength (.ok token) (fun _ => .ok second)) = (.ok first, .ok second) := rfl

#print axioms field_error_skips_length
#print axioms length_error_stays_ordered
#print axioms two_length_observations_can_differ
#print axioms fresh_bound
#print axioms preserve_full_index

end CoreWireVector
