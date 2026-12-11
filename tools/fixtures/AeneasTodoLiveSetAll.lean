import AeneasTodoCapturedIndex
import AeneasLiveSetAllWitness

set_option Aeneas.customDoElab false

namespace AeneasTodoLiveSetAll
open Aeneas.Std TodoMvcModel

theorem original_set_all_entry (model : todo.Model) (completed : Bool) :
    todo.set_all model completed = Aeneas.Std.bind (todo.set_all_loop model completed false 0#u32)
      (Aeneas.Std.uncurry fun tasks => Aeneas.Std.uncurry fun next_id =>
        Aeneas.Std.uncurry fun filter changed => .ok (changed, { tasks, next_id, filter })) := by
  rw [todo.set_all.eq_def]

private def firstOrderLoop (completed : Bool) (model : todo.Model) (changed : Bool) (index : U32) :=
  loop (fun (current, dirty, cursor) =>
    AeneasTodoCapturedIndex.firstOrderStep completed current dirty cursor) (model, changed, index)

theorem original_loop_first_order (completed : Bool) (model : todo.Model) (changed : Bool)
    (index : U32) :
    todo.set_all_loop model completed changed index = firstOrderLoop completed model changed index := by
  rw [todo.set_all_loop.eq_def]
  unfold firstOrderLoop
  have body :
      (fun (state : todo.Model × Bool × U32) =>
        todo.set_all_loop.body completed state.1 state.2.1 state.2.2) =
      (fun state => AeneasTodoCapturedIndex.firstOrderStep completed state.1 state.2.1 state.2.2) :=
    funext fun state => AeneasTodoCapturedIndex.source_set_all_first_order completed state.1 state.2.1 state.2.2
  change loop (fun state => todo.set_all_loop.body completed state.1 state.2.1 state.2.2)
      (model, changed, index) = _
  rw [body]

theorem source_eq (model : todo.Model) (completed : Bool) :
    todo.set_all model completed = Aeneas.Std.bind (firstOrderLoop completed model false 0#u32)
      (Aeneas.Std.uncurry fun tasks => Aeneas.Std.uncurry fun next_id =>
        Aeneas.Std.uncurry fun filter changed => .ok (changed, { tasks, next_id, filter })) := by
  rw [original_set_all_entry, original_loop_first_order]

theorem full_width_cursor (index : U32) : (UScalar.cast .Usize index).val = index.val := by
  scalar_tac

theorem bounds_before_index (completed : Bool) (model : todo.Model) (changed : Bool)
    (index : U32) (outside : model.tasks.val.length ≤ index.val) :
    todo.set_all_loop.body completed model changed index =
      .ok (.done (model.tasks, model.next_id, model.filter, changed)) := by
  have guard : ¬ UScalar.cast .Usize index < alloc.vec.Vec.len model.tasks := by
    change ¬ (UScalar.cast .Usize index).val < (alloc.vec.Vec.len model.tasks).val
    rw [full_width_cursor, alloc.vec.Vec.len_val]
    exact Nat.not_lt.mpr outside
  rw [AeneasTodoCapturedIndex.source_set_all_first_order]
  simp only [AeneasTodoCapturedIndex.firstOrderStep, lift, bind_tc_eq, bind_ok, ite_eq_right guard]

open Lean Elab Command in
run_cmd do
  let roles ← liftTermElabM <| AeneasLiveSetAllWitness.check
    `TodoDomLinked ``todo.set_all ``todo.set_all_loop ``todo.set_all_loop.body
    ``todo.Model ``todo.Task `tasks `done
  let exact := roles.compress
  let serializedPrefix := (exact.dropEnd 1).toString ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `rolePrefix) : String := $(quote serializedPrefix)))
  liftIO <| IO.FS.writeFile "roles.json" (exact ++ "\n")
  logInfo "Checked the set-all entry and its live Model layout"

-- The source object and LLBC stamps are computed by the driver. The final
-- certificate compares the entire document, including those exact stamps.
def witnessParts (artifacts : String) : String × String × String :=
  (rolePrefix, artifacts, "}\n")

def joinParts (parts : String × String × String) : String :=
  parts.1 ++ parts.2.1 ++ parts.2.2

def witnessDocument (artifacts : String) : String := joinParts (witnessParts artifacts)

#print axioms original_set_all_entry
#print axioms original_loop_first_order
#print axioms source_eq
#print axioms full_width_cursor
#print axioms bounds_before_index

end AeneasTodoLiveSetAll
