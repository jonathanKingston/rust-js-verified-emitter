import AeneasScalar

namespace AeneasVectorAppend
open Aeneas.Std AeneasScalar

private theorem resultFits {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) : (before.val ++ [item]).length ≤ Usize.max := by
  have nextFits : before.val.length + 1 ≤ U32.max := fits
  have maxFits : U32.max ≤ Usize.max := by scalar_tac
  simpa using nextFits.trans maxFits

theorem push_bounded {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) :
    alloc.vec.Vec.push before item =
      .ok (alloc.vec.Vec.from (before.val ++ [item]) (resultFits before item fits)) := by
  have nextFits : before.val.length + 1 ≤ U32.max := fits
  simp [alloc.vec.Vec.push, nextFits, List.concat_eq_append]

theorem append_retains_prefix {α : Type} (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) :
    (do return (before.val, (← before.push item).val)) = .ok (before.val, before.val ++ [item]) := by
  simp [push_bounded before item fits, bind_tc_eq, pure_tc_eq]

theorem append_refuses_dense_limit (element : VectorElement) (values : List Value) (value : Value)
    (full : U32.max ≤ values.length) :
    evalVectorAppend element (some (.vector element values)) (some value) =
      .fail .maximumSizeExceeded := by
  simp [evalVectorAppend, Nat.not_lt_of_ge full]

#print axioms push_bounded
#print axioms append_retains_prefix
#print axioms append_refuses_dense_limit
end AeneasVectorAppend
