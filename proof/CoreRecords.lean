import Std
/- Small immutable typed-record model. Fields may themselves denote nested
records. This does not prove the Rust validator, type-fact reconstruction, JS
array/object representation, ownership lowering or mutable-reference semantics. -/
namespace CoreRecords
structure Record {n : Nat} (tag : Nat) (fields : Fin n → Type) where
  get : (index : Fin n) → fields index

variable {n tag : Nat} {fields : Fin n → Type}

def construct (values : (index : Fin n) → fields index) : Record tag fields := ⟨values⟩
def replace (original : Record tag fields) (index : Fin n) (value : fields index) : Record tag fields :=
  ⟨fun other => if equal : other = index then equal.symm ▸ value else original.get other⟩

theorem project_construct (values : (index : Fin n) → fields index) (index : Fin n) :
    (construct values : Record tag fields).get index = values index := rfl

theorem project_replaced (original : Record tag fields) (index : Fin n) (value : fields index) :
    (replace original index value).get index = value := by simp [replace]

theorem project_other (original : Record tag fields) (index other : Fin n)
    (value : fields index) (different : other ≠ index) :
    (replace original index value).get other = original.get other := by simp [replace, different]

theorem record_ext (left right : Record tag fields) (equal : ∀ i, left.get i = right.get i) : left = right := by
  cases left with
  | mk left => cases right with
    | mk right => congr; exact funext equal

theorem last_write_wins (original : Record tag fields) (index : Fin n)
    (first second : fields index) :
    replace (replace original index first) index second = replace original index second := by
  apply record_ext
  intro other
  by_cases equal : other = index
  · subst other; simp [replace]
  · simp [replace, equal]

theorem saved_copy_and_replaced_value (original : Record tag fields) (index : Fin n)
    (value : fields index) :
    (let copy := original; let updated := replace copy index value;
      (original.get index, updated.get index)) = (original.get index, value) := by
  simp [replace]
end CoreRecords
#print axioms CoreRecords.project_construct
#print axioms CoreRecords.project_replaced
#print axioms CoreRecords.project_other
#print axioms CoreRecords.last_write_wins
#print axioms CoreRecords.saved_copy_and_replaced_value
