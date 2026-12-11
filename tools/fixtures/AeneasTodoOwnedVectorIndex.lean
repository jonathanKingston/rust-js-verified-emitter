import TodoDom
import AeneasCalls
import CoreVectorIndex
import Lean

set_option Aeneas.customDoElab false
namespace TodoOwnedVectorIndexEvidence
open Aeneas.Std AeneasScalar Lean Elab Command Meta

theorem pinned_index_agrees_with_core {α : Type} (values : alloc.vec.Vec α) (index : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values index =
      match CoreVectorIndex.read values.val index.val with
      | some value => Result.ok value
      | none => Result.fail .arrayOutOfBounds := by
  rw [alloc.vec.Vec.index_slice_index]
  by_cases inside : index.val < values.val.length
  · rw [CoreVectorIndex.in_bounds_reads_value _ _ inside]
    simp [alloc.vec.Vec.index_usize, inside]
  · rw [CoreVectorIndex.out_of_bounds_refuses _ _ (Nat.not_lt.mp inside)]
    simp [alloc.vec.Vec.index_usize, inside]

theorem pinned_index_rejects_full_width {α : Type} (values : alloc.vec.Vec α) (index : Usize)
    (outside : values.val.length ≤ index.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values index = Result.fail .arrayOutOfBounds := by
  rw [pinned_index_agrees_with_core, CoreVectorIndex.out_of_bounds_refuses _ _ outside]

theorem exported_index_agrees_with_core {α : Type} (element : VectorElement)
    (encode : α → Value) (values : alloc.vec.Vec α) (index : Usize) :
    evalVectorIndex element (some (encodeVector element encode values)) (some (.usize index)) =
      match CoreVectorIndex.read values.val index.val with
      | some value => Result.ok (encode value)
      | none => Result.fail .arrayOutOfBounds := by
  rw [evalVectorIndex_encodeVector, pinned_index_agrees_with_core]
  split
  · exact Aeneas.Std.bind_ok _ _
  · exact Aeneas.Std.bind_fail _ _

run_cmd
  liftTermElabM do
    let source ← getConstInfo `TodoMvcModel.todo.clear_completed_loop.body
    let some body := source.value? | throwError "expected retained clear-completed loop body"
    let task := mkConst ``TodoMvcModel.todo.Task
    let usizeInstance := mkApp (mkConst ``core.slice.index.SliceIndexUsizeSlice [.zero]) task
    let some index := body.find? (fun e =>
      e.isAppOfArity ``alloc.vec.Vec.index 6 && e.getAppArgs[0]! == task &&
        e.getAppArgs[3]! == usizeInstance)
      | throwError "expected retained owned Task vector usize index call"
    unless index.getAppArgs[2]! == task do throwError "expected nominal Task result"
    logInfo "Found the original owned Task vector usize index"
    let remove := `TodoMvcModel.alloc.vec.Vec.remove
    unless (body.find? (fun e => e.getAppFn.isConstOf remove)).isSome do
      throwError "expected original Vec::remove in the same loop body"
    let .axiomInfo _ ← getConstInfo remove | throwError "expected retained opaque Vec::remove"
    unless (← getUnfoldEqnFor? remove (nonRec := true)).isNone do
      throwError "expected Vec::remove to have no source equation"
    logInfo "The same retained loop calls opaque Vec::remove without an unfolding theorem"

#print axioms pinned_index_agrees_with_core
#print axioms pinned_index_rejects_full_width
#print axioms exported_index_agrees_with_core
end TodoOwnedVectorIndexEvidence
