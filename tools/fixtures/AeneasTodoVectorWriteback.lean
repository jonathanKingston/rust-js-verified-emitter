import AeneasVectorWriteback
import TodoDom
import Writeback

namespace AeneasTodoVectorWriteback
open Aeneas.Std Aeneas.Std.Result Lean Meta Elab Command
open Writeback (Task)
abbrev Tasks := alloc.vec.Vec Task

set_option linter.unusedVariables false

-- Deliberately typed source counterexamples to the narrow closure check.
private def twice (items : Tasks) (index : Usize) (done : Bool) : Result (Tasks × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  let updated := back { task with done }
  ok (updated, back { task with done })

private def escape (items : Tasks) (index : Usize) (done : Bool) :
    Result ((Task → Tasks) × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  let updated := back { task with done }
  ok (back, updated)

private def wrongIndex (items : Tasks) (index other : Usize) (done : Bool) :
    Result (Bool × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items other
  let updated := back { task with done }
  ok (done, updated)

private def wrongField (items : Tasks) (index : Usize) (id : U32) (done : Bool) :
    Result (Bool × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  let updated := back { task with id, done }
  ok (done, updated)

private def discard (items : Tasks) (index : Usize) (done : Bool) : Result (Bool × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  let updated := back { task with done }
  ok (done, items)

private def anotherIndex (items : Tasks) (index : Usize) : Result (Task × (Task → Tasks)) :=
  alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index

private def wrongCallee (items : Tasks) (index : Usize) (done : Bool) : Result (Bool × Tasks) := do
  let (task, back) ← anotherIndex items index
  let updated := back { task with done }
  ok (done, updated)

private def twiceResult (items : Tasks) (index : Usize) (done : Bool) : Result (Tasks × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  let updated := back { task with done }
  ok (updated, updated)

private def inBranch (items : Tasks) (index : Usize) (done : Bool) : Result (Bool × Tasks) := do
  let (task, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) items index
  if done then
    let updated := back { task with done }
    ok (done, updated)
  else ok (done, items)

run_cmd liftTermElabM do
  let clean : AeneasVectorWriteback.Shape := ⟨0, none, 1, ``Writeback.Task, `done,
    [(``Result.ok, 1), (``Prod.mk, 3)]⟩
  unless (← AeneasVectorWriteback.check ``Writeback.update clean) == 2 do
    throwError "changed the fresh writeback continuation order"
  let todo : AeneasVectorWriteback.Shape := ⟨1, some ``TodoMvcModel.todo.Model.tasks, 3,
    ``TodoMvcModel.todo.Task, `done,
    [(``Result.ok, 1), (``ControlFlow.cont, 2), (``Prod.mk, 2), (``TodoMvcModel.todo.Model.mk, 0)]⟩
  unless (← AeneasVectorWriteback.check ``TodoMvcModel.todo.set_all_loop.body todo) == 2 do
    throwError "changed the retained writeback continuation order"
  for (decl, reason) in [
      (``twice, "writeback closure escapes or is used more than once"),
      (``escape, "writeback closure escapes or is used more than once"),
      (``wrongIndex, "writeback index differs from the expected index"),
      (``wrongField, "writeback must preserve every other field of the indexed row"),
      (``discard, "expected a single final writeback let"),
      (``wrongCallee, "expected one registered Vec::index_mut writeback"),
      (``twiceResult, "writeback result used more than once"),
      (``inBranch, "expected a single final writeback let")] do
    let refusal ← try
      let _ ← AeneasVectorWriteback.check decl clean
      pure none
    catch error =>
      pure (some (← error.toMessageData.toString))
    unless refusal == some reason do
      throwError "unexpected writeback check for {decl}: {refusal}"
  logInfo "Checked actual and fresh writeback terms and eight rejected substitutions"

set_option Aeneas.customDoElab false

theorem update_at_index (items : Tasks) (index : Usize) (before : U32) (completed : Bool)
    (inside : index.val < items.val.length) :
    Writeback.update items index before completed =
      let task := items.val[index.val]'inside
      Aeneas.Std.bind (before + 1#u32) (fun next =>
        .ok (next, items.set index { task with done := completed })) := by
  have lookup := List.getElem?_eq_getElem (l := items.val) inside
  rw [Writeback.update.eq_def]
  simp only [bind_tc_eq, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, lookup, bind_ok, Aeneas.Std.uncurry]
  cases (items.val[index.val]'inside).done <;> cases completed <;> simp [*, bind_ok]

theorem out_of_bounds_precedes_overflow (items : Tasks) (index : Usize) (completed : Bool)
    (outside : items.val.length ≤ index.val) :
    Writeback.update items index 4294967295#u32 completed = .fail .arrayOutOfBounds := by
  rw [Writeback.update.eq_def]
  simp [bind_tc_eq, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_none outside]

theorem inside_overflow_skips_writeback (items : Tasks) (index : Usize) (completed : Bool)
    (inside : index.val < items.val.length) :
    Writeback.update items index 4294967295#u32 completed = .fail .integerOverflow := by
  rw [update_at_index items index _ _ inside]
  have overflow : (4294967295#u32 + 1#u32) = Result.fail .integerOverflow := rfl
  simp only [overflow, bind_fail]

theorem previous_row_stays_updated (items : Tasks) (index first : Usize) (completed : Bool)
    (inside : index.val < items.val.length) (other : first.val ≠ index.val)
    (firstInside : first.val < items.val.length) :
    let result := items.set index { items.val[index.val]'inside with done := completed }
    result[first]'(by
      change first.val < result.length
      have sameLength : result.length = items.length := alloc.vec.Vec.set_length _ _ _
      exact sameLength.symm ▸ firstInside) = items[first]'firstInside := by
  dsimp only
  apply alloc.vec.Vec.getElem_set_neq
  intro same
  exact other (congrArg (fun i : Usize => i.val) same.symm)

#print axioms update_at_index
#print axioms out_of_bounds_precedes_overflow
#print axioms inside_overflow_skips_writeback
#print axioms previous_row_stays_updated

end AeneasTodoVectorWriteback
