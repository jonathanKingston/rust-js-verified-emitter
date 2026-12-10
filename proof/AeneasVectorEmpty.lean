import AeneasScalar
namespace AeneasVectorEmpty
open Aeneas Aeneas.Std AeneasScalar

-- These are model laws. Actual source/certificate checks and Core/JS
-- preservation are separate obligations.
theorem eval_empty (element : VectorElement) (params locals : List Value) :
    evalExpr params locals (.vectorEmpty element) = some (.vector element []) := by
  simp only [evalExpr]

theorem empty_tag_injective (left right : VectorElement)
    (same : Value.vector left [] = Value.vector right []) : left = right := by
  cases same
  rfl

theorem empty_is_not_text (element : VectorElement) (text : String) :
    Value.vector element [] ≠ Value.string text := by
  intro same
  cases same

-- The actual source element codec and actual Vec value view are both retained.
theorem source_empty_view {α : Type} (element : VectorElement) (encode : α → Value) :
    encodeVector element encode (alloc.vec.Vec.new α) = .vector element [] :=
  encodeVector_new element encode
end AeneasVectorEmpty
#print axioms AeneasVectorEmpty.eval_empty
#print axioms AeneasVectorEmpty.empty_tag_injective
#print axioms AeneasVectorEmpty.empty_is_not_text
#print axioms AeneasVectorEmpty.source_empty_view
