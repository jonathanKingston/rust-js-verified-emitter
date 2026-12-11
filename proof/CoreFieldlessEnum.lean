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

end CoreFieldlessEnum
#print axioms CoreFieldlessEnum.constructed_membership
#print axioms CoreFieldlessEnum.equal_tags_do_not_equate_layouts
