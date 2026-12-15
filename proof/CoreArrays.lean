import Std

/- Mathematical immutable-array laws only. Lists model finite flat payloads.
   These lemmas do not prove the Rust validator/TypeFacts, Arc allocation,
   machine-width conversion, interpreter frames/effects, source extraction,
   JavaScript representation or Oxc printing. No array frontend/JS admission. -/
namespace CoreArrays
inductive Error where | indexOutOfBounds deriving DecidableEq, Repr

def get (values : List α) (index : Nat) : Except Error α :=
  if h : index < values.length then .ok values[index] else .error .indexOutOfBounds

def setCopy (values : List α) (index : Nat) (value : α) : Except Error (List α) :=
  if index < values.length then .ok (values.set index value) else .error .indexOutOfBounds

theorem get_in_bounds (values : List α) (index : Nat) (h : index < values.length) :
    get values index = .ok values[index] := by simp [get, h]

theorem get_out_of_bounds (values : List α) (index : Nat) (h : values.length ≤ index) :
    get values index = .error .indexOutOfBounds := by simp [get, Nat.not_lt.mpr h]

theorem set_out_of_bounds (values : List α) (index : Nat) (value : α)
    (h : values.length ≤ index) : setCopy values index value = .error .indexOutOfBounds := by
  simp [setCopy, Nat.not_lt.mpr h]

theorem set_preserves_length {values changed : List α} {index : Nat} {value : α}
    (h : setCopy values index value = .ok changed) : changed.length = values.length := by
  unfold setCopy at h
  split at h
  · cases h; simp
  · cases h

theorem get_set_same (values : List α) (index : Nat) (value : α)
    (h : index < values.length) : get (values.set index value) index = .ok value := by
  simp [get, h]

theorem get_set_other (values : List α) (index observed : Nat) (value : α)
    (h : observed < values.length) (distinct : index ≠ observed) :
    get (values.set index value) observed = get values observed := by
  simp [get, h, List.getElem_set_ne distinct]

/- A successful full-width bound check preserves the original index, before
   a separately modelled host conversion. No modulo/truncation precedes it. -/
def checkedIndex (length index : Nat) : Except Error Nat :=
  if index < length then .ok index else .error .indexOutOfBounds

theorem successful_index_identity {length index bounded : Nat}
    (h : checkedIndex length index = .ok bounded) : bounded = index ∧ index < length := by
  unfold checkedIndex at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem bounds_before_conversion (length index : Nat) (convert : Nat → Except Error β)
    (outside : length ≤ index) : (checkedIndex length index >>= convert) = .error .indexOutOfBounds := by
  simp only [checkedIndex, ite_eq_right (Nat.not_lt.mpr outside)]
  rfl

theorem empty_get (index : Nat) : get ([] : List α) index = .error .indexOutOfBounds := by
  simp [get]

theorem failure_skips_continuation (next : α → Except Error β) :
    ((.error .indexOutOfBounds : Except Error α) >>= next) = .error .indexOutOfBounds := rfl

/- A failed primitive test has no mathematical integer. Otherwise the
Number or BigInt is represented by its exact integer, before conversion.
The accepted continuation may retain the original value (including -0).
Short-circuit evaluation and mixed JS relational semantics are separate
implementation obligations. -/
theorem combined_index_guard {β : Type} (primitive : Option Int) (bound : Nat)
    (accept : Int → β) (reject : β) :
    (match primitive with
      | none => reject
      | some i => if i < 0 then reject else if (bound : Int) ≤ i then reject else accept i) =
    (if primitive.isNone || primitive.getD 0 < 0 || (bound : Int) ≤ primitive.getD 0 then reject
     else accept (primitive.getD 0)) := by
  cases primitive with
  | none => rfl
  | some i =>
    by_cases neg : i < 0
    · simp [neg]
    · simp [neg]

theorem accepted_index_exact_range (i : Int) (bound : Nat)
    (u32 : bound ≤ 4294967295) (lo : ¬ i < 0) (hi : ¬ (bound : Int) ≤ i) :
    0 ≤ i ∧ i < 9007199254740992 := by omega

#print axioms combined_index_guard
#print axioms accepted_index_exact_range

#print axioms get_in_bounds
#print axioms get_out_of_bounds
#print axioms set_out_of_bounds
#print axioms set_preserves_length
#print axioms get_set_same
#print axioms get_set_other
#print axioms successful_index_identity
#print axioms bounds_before_conversion
#print axioms empty_get
#print axioms failure_skips_continuation
end CoreArrays
