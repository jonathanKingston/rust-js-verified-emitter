import AeneasTodoCapturedIndex
import AeneasDrainLayout

set_option Aeneas.customDoElab false

namespace AeneasTodoLiveSetAll
open Aeneas.Std TodoMvcModel

theorem original_set_all_entry (model : todo.Model) (completed : Bool) :
    todo.set_all model completed = Aeneas.Std.bind (todo.set_all_loop model completed false 0#u32)
      (Aeneas.Std.uncurry fun tasks => Aeneas.Std.uncurry fun next_id =>
        Aeneas.Std.uncurry fun filter changed => .ok (changed, { tasks, next_id, filter })) := by
  rw [todo.set_all.eq_def]

open Lean Meta in
private def declaredFields (nominal : Name) : MetaM (Array Name) := do
  let some info := getStructureInfo? (← getEnv) nominal
    | throwError "missing checked set-all source record"
  pure info.fieldNames

open Lean Elab Command in
run_cmd do
  let data ← liftTermElabM do
    let some vector := (← declaredFields ``todo.Model).findIdx? (· == `tasks)
      | throwError "missing checked set-all vector field"
    let some item := (← declaredFields ``todo.Task).findIdx? (· == `done)
      | throwError "missing checked set-all field"
    let layout ← AeneasDrainLayout.encodeRecord ``todo.Model
    pure <| Json.mkObj [
      ("format", toJson "aeneas-live-set-all-v1"),
      ("declaration", toJson (``todo.set_all).toString),
      ("body", toJson (``todo.set_all_loop.body).toString),
      ("vectorField", toJson vector), ("boolField", toJson item), ("layout", layout)]
  liftIO <| IO.FS.writeFile "roles.json" (data.compress ++ "\n")
  logInfo "Checked the set-all entry and its live Model layout"

#print axioms original_set_all_entry

end AeneasTodoLiveSetAll
