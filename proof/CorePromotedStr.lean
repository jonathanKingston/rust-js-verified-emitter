import Std

/- Immutable UTF-8 value model. The LLBC metadata decoder, Oxc printer and
   JavaScript string representation are separate from these lemmas. -/
namespace CorePromotedStr

def promote (width borrowLength declaredLength : Nat) (text : String) : Option String :=
  if borrowLength = declaredLength ∧ declaredLength = text.utf8ByteSize ∧
      declaredLength < 2 ^ width then some text else none

def reborrow (parent metadataBase : Nat) (text : String) : Option String :=
  if parent = metadataBase then some text else none

theorem admitted_literal {width borrowLength declaredLength : Nat} {text result : String}
    (accepted : promote width borrowLength declaredLength text = some result) :
    result = text ∧ borrowLength = result.toByteArray.size ∧ declaredLength < 2 ^ width := by
  unfold promote at accepted
  split at accepted
  · rename_i h
    obtain ⟨same, length, fits⟩ := h
    cases accepted
    exact ⟨rfl, same.trans length, fits⟩
  · contradiction

theorem different_metadata_rejects (width borrowLength declaredLength : Nat) (text : String)
    (different : borrowLength ≠ declaredLength) :
    promote width borrowLength declaredLength text = none := by simp [promote, different]

theorem matching_base_preserves_text (id : Nat) (text : String) :
    reborrow id id text = some text := by simp [reborrow]

theorem different_base_rejects (parent metadataBase : Nat) (text : String)
    (different : parent ≠ metadataBase) :
    reborrow parent metadataBase text = none := by simp [reborrow, different]

end CorePromotedStr
#print axioms CorePromotedStr.admitted_literal
#print axioms CorePromotedStr.different_metadata_rejects
#print axioms CorePromotedStr.matching_base_preserves_text
#print axioms CorePromotedStr.different_base_rejects
