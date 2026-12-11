import AeneasVectorAppend

set_option Aeneas.customDoElab false

open Aeneas.Std AeneasScalar

theorem private_append_agrees_below_dense_limit {α : Type} (element : VectorElement)
    (encode : α → Value) (before : alloc.vec.Vec α) (item : α)
    (fits : before.val.length < U32.max) :
    evalVectorAppend element (some (encodeVector element encode before)) (some (encode item)) =
      (do return encodeVector element encode (← before.push item)) := by
  simp [evalVectorAppend, encodeVector, AeneasVectorAppend.push_bounded before item fits,
    alloc.vec.Vec.from_val, fits, bind_tc_eq, pure_tc_eq]

theorem private_append_can_disagree_at_dense_limit {α : Type} (element : VectorElement)
    (encode : α → Value) (item : α) (wide : U32.max < Usize.max) :
    ∃ before after : alloc.vec.Vec α,
      before.val.length = U32.max ∧ before.push item = .ok after ∧
      evalVectorAppend element (some (encodeVector element encode before)) (some (encode item)) =
        .fail .maximumSizeExceeded := by
  let before := alloc.vec.Vec.from (List.replicate U32.max item)
    (by simpa using Nat.le_of_lt wide)
  have length : before.val.length = U32.max := by simp [before, alloc.vec.Vec.from_val]
  have nextFits : before.val.length + 1 ≤ Usize.max := by simpa [length] using wide
  let after := alloc.vec.Vec.from (before.val ++ [item]) (by simpa using nextFits)
  refine ⟨before, after, length, ?_, ?_⟩
  · simp [alloc.vec.Vec.push, after, nextFits, List.concat_eq_append]
  · exact AeneasVectorAppend.append_refuses_dense_limit element (before.val.map encode) (encode item)
      (by simp [length])

#print axioms private_append_agrees_below_dense_limit
#print axioms private_append_can_disagree_at_dense_limit
