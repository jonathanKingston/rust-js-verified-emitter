import AeneasTodoApplyWrite
import Lean

namespace AeneasTodoLiveApplyReplay

open Aeneas.Std TodoMvcModel
open Lean Elab Command

theorem original_schedule (app : App) (save : Bool) :
    apply app save = (if save then do
      let saved ← todo.snapshot app.model
      dom_write_json AeneasTodoApplyWrite.rustKey saved
      view.render app.model app.editing
    else view.render app.model app.editing) := by
  cases save
  · exact AeneasTodoApplyWrite.source_apply_without_save app
  · exact AeneasTodoApplyWrite.source_apply_with_save app

run_cmd
  let some artifacts ← liftIO (IO.getEnv "AENEAS_LIVE_APPLY_ARTIFACTS")
    | throwError "missing Apply source artifact stamps"
  let some witness ← liftIO (IO.getEnv "AENEAS_LIVE_APPLY_WITNESS")
    | throwError "missing Apply witness path"
  let mode ← liftIO (IO.getEnv "AENEAS_LIVE_APPLY_MODE")
  let header ← match Json.parse (← liftIO (IO.FS.readFile artifacts)) with
    | .ok header => pure header
    | .error error => throwError error
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-live-apply-v1"), ("artifacts", header),
    ("apply", toJson "TodoMvcModel.apply"),
    ("snapshot", toJson "TodoMvcModel.todo.snapshot"),
    ("render", toJson "TodoMvcModel.view.render"),
    ("app", toJson "TodoMvcModel.App"), ("model", toJson "TodoMvcModel.todo.Model"),
    ("write", toJson "TodoMvcModel.dom_write_json"),
    ("key", toJson AeneasTodoApplyWrite.storageKey)
  ]).compress ++ "\n"
  if mode == some "emit" then
    liftIO (IO.FS.writeFile witness expected)
  else
    unless (← liftIO (IO.FS.readBinFile witness)) == expected.toUTF8 do
      throwError "Apply witness differs from exact checked source roles"

#print axioms original_schedule
#print axioms AeneasTodoApplyWrite.live_write_failure_preserves_error_and_state
#print axioms AeneasTodoApplyWrite.live_success_observes_model_and_editing_after_write

end AeneasTodoLiveApplyReplay
