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

/- The successful result is the captured element token. Transport errors
   remain ordered and bounds failure neither indexes nor observes the field. -/
def observeElement (length : Except Nat Nat) (index : Nat)
    (elementAt : Nat → Except Nat Nat) (field : Nat → Except Nat Nat) : Except Nat Nat :=
  length.bind (fun len => (checkedRead len index elementAt).bind field)

theorem failed_length_skips_index (error index : Nat)
    (elementAt field : Nat → Except Nat Nat) :
    observeElement (.error error) index elementAt field = .error error := rfl

theorem bounds_fail_before_index_and_field (length index : Nat)
    (elementAt field : Nat → Except Nat Nat) (outside : length ≤ index) :
    observeElement (.ok length) index elementAt field = .error 0 := by
  simp [observeElement, checkedRead, outside, Except.bind]

theorem observed_field_uses_captured_token (length index token : Nat)
    (elementAt field : Nat → Except Nat Nat) (inside : index < length)
    (captured : elementAt index = .ok token) :
    observeElement (.ok length) index elementAt field = field token := by
  simp [observeElement, checkedRead, Nat.not_le.mpr inside, captured, Except.bind]

#print axioms failed_length_skips_index
#print axioms bounds_fail_before_index_and_field
#print axioms observed_field_uses_captured_token
#print axioms field_error_skips_length
#print axioms length_error_stays_ordered
#print axioms two_length_observations_can_differ
#print axioms fresh_bound
#print axioms preserve_full_index

end CoreWireVector
