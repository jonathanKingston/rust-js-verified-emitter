import AeneasTodoHashChange
import Lean

namespace AeneasTodoLiveHashChangeReplay
open Lean Elab Command
open Aeneas.Std TodoMvcModel

theorem original_hash_change_binding (app : App) (handle : U32) :
    on_event app 6#u32 handle =
      Aeneas.Std.bind (route app.model) (fun model =>
        Aeneas.Std.bind (view.render model none) (fun _ =>
          .ok { app with model, editing := none })) :=
  AeneasTodoHashChange.source_hash_change app handle

run_cmd
  let some stamps ← liftIO (IO.getEnv "AENEAS_LIVE_HASH_ARTIFACTS")
    | throwError "missing HashChange source artifact stamps"
  let some witness ← liftIO (IO.getEnv "AENEAS_LIVE_HASH_WITNESS")
    | throwError "missing HashChange witness path"
  let mode ← liftIO (IO.getEnv "AENEAS_LIVE_HASH_MODE")
  let header ← match Json.parse (← liftIO (IO.FS.readFile stamps)) with
    | .ok value => pure value
    | .error error => throwError error
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-live-hash-change-v1"), ("artifacts", header),
    ("tag", toJson (6 : Nat)), ("root", toJson "TodoMvcModel.on_event"),
    ("route", toJson "TodoMvcModel.route"), ("apply", toJson "TodoMvcModel.apply"),
    ("hash", toJson "TodoMvcModel.js_dom.hash"), ("compare", toJson "TodoMvcModel.js_dom.text_eq"),
    ("filter", toJson "TodoMvcModel.todo.Filter"), ("labels", toJson ["#/active", "#/completed"]),
    ("values", toJson ([1, 2, 0] : List Nat))
  ]).compress ++ "\n"
  if mode == some "emit" then
    liftIO (IO.FS.writeFile witness expected)
  else
    unless (← liftIO (IO.FS.readBinFile witness)) == expected.toUTF8 do
      throwError "HashChange witness differs from exact checked source roles"

#print axioms original_hash_change_binding
#print axioms AeneasTodoHashChange.live_capture_failure_keeps_clear
#print axioms AeneasTodoHashChange.live_route_failure_skips_apply
#print axioms AeneasTodoHashChange.live_apply_starts_after_route_with_save_false

end AeneasTodoLiveHashChangeReplay
