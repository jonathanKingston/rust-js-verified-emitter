import Std

/- Model of a checked fieldless u32 enum value. Actual source validation and
   native JavaScript representation remain external to these lemmas. -/
namespace CoreFieldlessEnum

structure Value where
  layout : Nat
  tag : UInt32
  deriving DecidableEq

def construct (layout : Nat) (allowed : List UInt32) (tag : UInt32) : Option Value :=
  if allowed.contains tag then some ⟨layout, tag⟩ else none

theorem constructed_membership {layout : Nat} {allowed : List UInt32} {tag : UInt32}
    {result : Value} (h : construct layout allowed tag = some result) :
    result.layout = layout ∧ result.tag = tag ∧ tag ∈ allowed := by
  unfold construct at h
  split at h
  · rename_i member
    cases h
    exact ⟨rfl, rfl, by simpa using member⟩
  · contradiction

theorem equal_tags_do_not_equate_layouts (first second : Nat) (tag : UInt32)
    (distinct : first ≠ second) : Value.mk first tag ≠ Value.mk second tag := by
  intro same
  exact distinct (congrArg Value.layout same)

/- A private by-value receiver must have the declared layout. The method reads
   the tag and retires the caller's local. Lowerer and host-language refinement
   of this single-local model are separate obligations. -/
def consumeTag (layout : Nat) (receiver : Option Value) : Option (UInt32 × Option Value) :=
  match receiver with
  | none => none
  | some value => if value.layout = layout then some (value.tag, none) else none

theorem consumeTag_requires_live_nominal_receiver {layout : Nat} {receiver : Option Value}
    {tag : UInt32} {remaining : Option Value}
    (success : consumeTag layout receiver = some (tag, remaining)) :
    receiver = some ⟨layout, tag⟩ ∧ remaining = none ∧ consumeTag layout remaining = none := by
  cases receiver with
  | none => simp [consumeTag] at success
  | some value =>
    cases value with
    | mk actual original =>
      by_cases nominal : actual = layout
      · subst actual
        simp [consumeTag] at success
        rcases success with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl⟩
      · simp [consumeTag, nominal] at success

def select (tag : UInt32) (fallback : Nat) : List (UInt32 × Nat) → Nat
  | [] => fallback
  | (test, arm) :: rest => if tag = test then arm else select tag fallback rest

/-- An exhaustive dispatch can jump to its last arm after all other tests.
    The hypothesis models an admitted tag, not source or JavaScript validation. -/
theorem last_exhaustive_test_can_be_elided (tag last : UInt32) (arm fallback : Nat)
    (cases : List (UInt32 × Nat))
    (covered : tag = last ∨ tag ∈ cases.map Prod.fst) :
    select tag fallback (cases ++ [(last, arm)]) = select tag arm cases := by
  induction cases with
  | nil =>
    have equal : tag = last := by simpa using covered
    simp [select, equal]
  | cons head rest step =>
    rcases head with ⟨test, target⟩
    by_cases equal : tag = test
    · simp [select, equal]
    · simp [select, equal]
      apply step
      simpa [equal] using covered

end CoreFieldlessEnum
#print axioms CoreFieldlessEnum.constructed_membership
#print axioms CoreFieldlessEnum.equal_tags_do_not_equate_layouts
#print axioms CoreFieldlessEnum.consumeTag_requires_live_nominal_receiver
#print axioms CoreFieldlessEnum.last_exhaustive_test_can_be_elided
