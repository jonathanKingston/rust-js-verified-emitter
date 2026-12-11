import AeneasVectorAppend

open Aeneas.Std AeneasScalar

theorem restore_append_requires_a_reachable_dense_bound {α : Type} (element : VectorElement)
    (encode : α → Value) (before : alloc.vec.Vec α) (item : α)
    (atDenseLimit : U32.max ≤ before.val.length) (sourceHasRoom : before.val.length < Usize.max) :
    (∃ after, before.push item = .ok after) ∧
      evalVectorAppend element (some (encodeVector element encode before)) (some (encode item)) =
        .fail .maximumSizeExceeded := by
  have fits : before.val.length + 1 ≤ Usize.max := sourceHasRoom
  refine ⟨⟨alloc.vec.Vec.from (before.val ++ [item]) (by simpa using fits), ?_⟩, ?_⟩
  · simp [alloc.vec.Vec.push, fits, List.concat_eq_append]
  · exact AeneasVectorAppend.append_refuses_dense_limit element _ _ (by simpa using atDenseLimit)

#print axioms restore_append_requires_a_reachable_dense_bound
