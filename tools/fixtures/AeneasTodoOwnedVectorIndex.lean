import TodoDom
import CoreVectorIndex
import Lean

set_option Aeneas.customDoElab false
namespace TodoOwnedVectorIndexEvidence
open Aeneas.Std Lean Elab Command Meta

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

run_cmd
  liftTermElabM do
    let source ← getConstInfo `TodoMvcModel.todo.clear_completed_loop.body
    let task := mkConst ``TodoMvcModel.todo.Task
    let usizeInstance := mkApp (mkConst ``core.slice.index.SliceIndexUsizeSlice [.zero]) task
    let some index := source.value?.bind (fun body => body.find? (fun e =>
      e.isAppOfArity ``alloc.vec.Vec.index 6 && e.getAppArgs[0]! == task &&
        e.getAppArgs[3]! == usizeInstance))
      | throwError "expected retained owned Task vector usize index call"
    unless index.getAppArgs[2]! == task do throwError "expected nominal Task result"
    logInfo "Found the original owned Task vector usize index"

#print axioms pinned_index_agrees_with_core
#print axioms pinned_index_rejects_full_width
end TodoOwnedVectorIndexEvidence
