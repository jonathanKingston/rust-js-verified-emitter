import TodoDomLinked
import AeneasCapturedIndex

set_option Aeneas.customDoElab false

namespace AeneasTodoCapturedIndex
open Aeneas.Std TodoMvcModel

private abbrev AllStep := ControlFlow (todo.Model × Bool × U32)
  ((alloc.vec.Vec todo.Task) × U32 × todo.Filter × Bool)

private def firstOrderStep (completed : Bool) (model : todo.Model) (changed : Bool) (index : U32) :
    Result AllStep := do
  let search ← lift (UScalar.cast .Usize index)
  if search < alloc.vec.Vec.len model.tasks then
    let captured ← lift (UScalar.cast .Usize index)
    let task ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.Task) model.tasks captured
    Aeneas.Std.bind (if task.done != completed then .ok (true, completed) else .ok (changed, task.done))
      (Aeneas.Std.uncurry fun nextChanged done => do
        let next ← index + 1#u32
        let tasks := model.tasks.set captured { task with done }
        .ok (.cont ({ model with tasks }, nextChanged, next)))
  else .ok (.done (model.tasks, model.next_id, model.filter, changed))

theorem source_set_all_first_order (completed : Bool) (model : todo.Model) (changed : Bool)
    (index : U32) : todo.set_all_loop.body completed model changed index =
      firstOrderStep completed model changed index := by
  rw [todo.set_all_loop.body.eq_def]
  simp only [firstOrderStep, bind_tc_eq, AeneasCapturedIndex.eliminate_closure]

-- The specialized source witness keeps parameter and field names at the
-- verification edge. The generic adapter never dispatches by workload names.
open Lean Elab Command in
run_cmd liftTermElabM do
  let shape : AeneasVectorWriteback.Shape := ⟨1, some ``todo.Model.tasks, 3, ``todo.Task, `done,
    [(``Result.ok, 1), (``ControlFlow.cont, 2), (``Prod.mk, 2), (``todo.Model.mk, 0)]⟩
  AeneasCapturedIndex.requireSingleSite ``todo.set_all_loop.body shape 2
  let rejected ← try
    AeneasCapturedIndex.requireSingleSite ``todo.set_all_loop.body shape 1
    pure false
  catch error => pure ((← error.toMessageData.toString) ==
    "captured index has 2 intervening binds, expected 1")
  unless rejected do throwError "expected exact source witness refusal for shifted increment"
  logInfo "Checked the captured index in the unchanged linked TodoMVC source"

#print axioms source_set_all_first_order

end AeneasTodoCapturedIndex
