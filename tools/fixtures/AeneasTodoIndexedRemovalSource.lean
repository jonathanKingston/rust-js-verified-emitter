import TodoDomLinked
import AeneasLiveIndexedRemovalWitness

set_option Aeneas.customDoElab false

namespace AeneasTodoIndexedRemovalSource
open Aeneas.Std TodoMvcModel

abbrev Tasks := alloc.vec.Vec todo.Task
abbrev Remove := Tasks → Usize → Result (todo.Task × Tasks)
abbrev Found := Bool × Tasks × U32 × todo.Filter
abbrev ClearResult := Tasks × U32 × todo.Filter × Bool
abbrev ClearState := todo.Model × Bool × U32

def widened (cursor : U32) : Usize := UScalar.cast .Usize cursor

private def readTask (model : todo.Model) (cursor : Usize) : Result todo.Task :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.Task) model.tasks cursor

private noncomputable def originalRemove : Remove :=
  TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global

def removeStep (erase : Remove) (model : todo.Model) (wanted cursor : U32) :
    Result (ControlFlow U32 Found) :=
  let index := widened cursor
  if index < model.tasks.len then
    Aeneas.Std.bind (readTask model index) fun task =>
      if task.id = wanted then
        Aeneas.Std.bind (erase model.tasks index) (Aeneas.Std.uncurry fun _ remaining =>
          .ok (.done (true, remaining, model.next_id, model.filter)))
      else Aeneas.Std.bind (cursor + 1#u32) fun next => .ok (.cont next)
  else .ok (.done (false, model.tasks, model.next_id, model.filter))

def clearStep (erase : Remove) (model : todo.Model) (changed : Bool) (cursor : U32) :
    Result (ControlFlow ClearState ClearResult) :=
  let index := widened cursor
  if index < model.tasks.len then
    Aeneas.Std.bind (readTask model index) fun task =>
      if task.done then
        Aeneas.Std.bind (erase model.tasks index) (Aeneas.Std.uncurry fun _ remaining =>
          .ok (.cont ({ model with tasks := remaining }, true, cursor)))
      else Aeneas.Std.bind (cursor + 1#u32) fun next => .ok (.cont (model, changed, next))
  else .ok (.done (model.tasks, model.next_id, model.filter, changed))

theorem remove_step_exact (model : todo.Model) (wanted cursor : U32) :
    todo.change_loop.body model wanted true cursor = removeStep originalRemove model wanted cursor := by
  rw [todo.change_loop.body.eq_def]
  simp [removeStep, originalRemove, readTask, widened, lift]

theorem clear_step_exact (model : todo.Model) (changed : Bool) (cursor : U32) :
    todo.clear_completed_loop.body model changed cursor = clearStep originalRemove model changed cursor := by
  rw [todo.clear_completed_loop.body.eq_def]
  simp [clearStep, originalRemove, readTask, widened, lift]

def removeFirstOrder (erase : Remove) (model : todo.Model) (wanted : U32) : Result (Bool × todo.Model) :=
  Aeneas.Std.bind (loop (removeStep erase model wanted) 0#u32)
    (Aeneas.Std.uncurry fun changed => Aeneas.Std.uncurry fun tasks =>
      Aeneas.Std.uncurry fun next_id filter => .ok (changed, { tasks, next_id, filter }))

def clearFirstOrder (erase : Remove) (model : todo.Model) : Result (Bool × todo.Model) :=
  Aeneas.Std.bind (loop (fun (current, changed, cursor) => clearStep erase current changed cursor) (model, false, 0#u32))
    (Aeneas.Std.uncurry fun tasks => Aeneas.Std.uncurry fun next_id =>
      Aeneas.Std.uncurry fun filter changed => .ok (changed, { tasks, next_id, filter }))

theorem remove_first_order (model : todo.Model) (id : U32) :
    todo.remove model id = removeFirstOrder originalRemove model id := by
  rw [todo.remove.eq_def, todo.change.eq_def, todo.change_loop.eq_def, removeFirstOrder]
  have body : (fun cursor => todo.change_loop.body model id true cursor) = removeStep originalRemove model id :=
    funext (remove_step_exact model id)
  rw [body]

theorem clear_first_order (model : todo.Model) :
    todo.clear_completed model = clearFirstOrder originalRemove model := by
  rw [todo.clear_completed.eq_def, todo.clear_completed_loop.eq_def, clearFirstOrder]
  have body :
      (fun (state : ClearState) => todo.clear_completed_loop.body state.1 state.2.1 state.2.2) =
      (fun state => clearStep originalRemove state.1 state.2.1 state.2.2) :=
    funext fun state => clear_step_exact state.1 state.2.1 state.2.2
  change Aeneas.Std.bind (loop (fun (state : ClearState) =>
    todo.clear_completed_loop.body state.1 state.2.1 state.2.2) (model, false, 0#u32)) _ = _
  rw [body]

theorem full_width_cursor (cursor : U32) : (widened cursor).val = cursor.val := by
  unfold widened
  scalar_tac

theorem remove_bounds_before_observation (erase : Remove) (model : todo.Model) (wanted cursor : U32)
    (outside : model.tasks.val.length ≤ cursor.val) :
    removeStep erase model wanted cursor = .ok (.done (false, model.tasks, model.next_id, model.filter)) := by
  have h : ¬ widened cursor < model.tasks.len := by
    change ¬ (widened cursor).val < model.tasks.len.val
    rw [full_width_cursor, alloc.vec.Vec.len_val]
    exact Nat.not_lt.mpr outside
  simp [removeStep, h]

theorem clear_bounds_before_observation (erase : Remove) (model : todo.Model) (changed : Bool) (cursor : U32)
    (outside : model.tasks.val.length ≤ cursor.val) :
    clearStep erase model changed cursor = .ok (.done (model.tasks, model.next_id, model.filter, changed)) := by
  have h : ¬ widened cursor < model.tasks.len := by
    change ¬ (widened cursor).val < model.tasks.len.val
    rw [full_width_cursor, alloc.vec.Vec.len_val]
    exact Nat.not_lt.mpr outside
  simp [clearStep, h]

theorem match_removes_exact_index (erase : Remove) (model : todo.Model) (wanted cursor : U32)
    (task : todo.Task) (inside : widened cursor < model.tasks.len)
    (read : readTask model (widened cursor) = .ok task) (sameId : task.id = wanted) :
    removeStep erase model wanted cursor = Aeneas.Std.bind (erase model.tasks (widened cursor))
      (Aeneas.Std.uncurry fun _ remaining => .ok (.done (true, remaining, model.next_id, model.filter))) := by
  simp [removeStep, inside, read, sameId]

theorem mismatch_advances (erase : Remove) (model : todo.Model) (wanted cursor : U32)
    (task : todo.Task) (inside : widened cursor < model.tasks.len)
    (read : readTask model (widened cursor) = .ok task) (different : task.id ≠ wanted) :
    removeStep erase model wanted cursor = Aeneas.Std.bind (cursor + 1#u32) (fun next => .ok (.cont next)) := by
  simp [removeStep, inside, read, different]

theorem completed_revisits_exact_cursor (erase : Remove) (model : todo.Model) (changed : Bool) (cursor : U32)
    (task removed : todo.Task) (remaining : Tasks) (inside : widened cursor < model.tasks.len)
    (read : readTask model (widened cursor) = .ok task) (completed : task.done = true)
    (shifted : erase model.tasks (widened cursor) = .ok (removed, remaining)) :
    clearStep erase model changed cursor = .ok (.cont ({ model with tasks := remaining }, true, cursor)) := by
  simp [clearStep, inside, read, completed, shifted, Aeneas.Std.uncurry]

theorem open_row_advances (erase : Remove) (model : todo.Model) (changed : Bool) (cursor : U32)
    (task : todo.Task) (inside : widened cursor < model.tasks.len)
    (read : readTask model (widened cursor) = .ok task) (active : task.done = false) :
    clearStep erase model changed cursor =
      Aeneas.Std.bind (cursor + 1#u32) (fun next => .ok (.cont (model, changed, next))) := by
  simp [clearStep, inside, read, active]

theorem removal_failure_precedes_continuation (erase : Remove) (model : todo.Model) (changed : Bool)
    (cursor : U32) (task : todo.Task) (error : Error) (inside : widened cursor < model.tasks.len)
    (read : readTask model (widened cursor) = .ok task) (completed : task.done = true)
    (failed : erase model.tasks (widened cursor) = .fail error) :
    clearStep erase model changed cursor = .fail error := by
  simp [clearStep, inside, read, completed, failed]

open Lean Elab Command in
run_cmd do
  let roles ← liftTermElabM <| AeneasLiveIndexedRemovalWitness.check `TodoDomLinked
    ``todo.Model ``todo.Task `tasks `id `done `TodoMvcModel.alloc.vec.Vec.remove ``todo.change
    ⟨``todo.remove, ``todo.change_loop, ``todo.change_loop.body⟩
    ⟨``todo.clear_completed, ``todo.clear_completed_loop, ``todo.clear_completed_loop.body⟩
  let encoded := roles.compress
  let serializedPrefix := (encoded.dropEnd 1).toString ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `rolePrefix) : String := $(quote serializedPrefix)))
  liftIO <| IO.FS.writeFile "roles.json" (encoded ++ "\n")
  logInfo "Checked exact first-order Task removal and same-cursor clear roles"

def witnessParts (artifacts : String) : String × String × String :=
  (rolePrefix, artifacts, "}\n")

#print axioms remove_step_exact
#print axioms clear_step_exact
#print axioms remove_first_order
#print axioms clear_first_order
#print axioms full_width_cursor
#print axioms remove_bounds_before_observation
#print axioms clear_bounds_before_observation
#print axioms match_removes_exact_index
#print axioms mismatch_advances
#print axioms completed_revisits_exact_cursor
#print axioms open_row_advances
#print axioms removal_failure_precedes_continuation

end AeneasTodoIndexedRemovalSource
