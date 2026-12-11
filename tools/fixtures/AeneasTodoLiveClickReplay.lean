import AeneasTodoClick
import Lean

namespace AeneasTodoLiveClickReplay
open Lean Elab Command
open Aeneas.Std TodoMvcModel

theorem original_click_binding (app : App) (handle : U32) :
    on_event app 2#u32 handle = AeneasTodoClick.runClick
      { matchesSelector := «matches»
        pickId := AeneasTodoClick.targetId js_dom.Event.closest js_dom.Element.id
        clear := todo.clear_completed
        remove := todo.remove
        render := apply } app { raw := handle } :=
  AeneasTodoClick.source_click app handle

run_cmd
  let some stamps ← liftIO (IO.getEnv "AENEAS_LIVE_CLICK_ARTIFACTS")
    | throwError "missing Click source artifact stamps"
  let some witness ← liftIO (IO.getEnv "AENEAS_LIVE_CLICK_WITNESS")
    | throwError "missing Click witness path"
  let mode ← liftIO (IO.getEnv "AENEAS_LIVE_CLICK_MODE")
  let header ← match Json.parse (← liftIO (IO.FS.readFile stamps)) with
    | .ok value => pure value
    | .error error => throwError error
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-live-click-v1"), ("artifacts", header), ("tag", toJson (2 : Nat)),
    ("root", toJson "TodoMvcModel.on_event"), ("caller", toJson "TodoMvcModel.click"),
    ("matches", toJson "TodoMvcModel.matches"), ("targetId", toJson "TodoMvcModel.target_id"),
    ("clear", toJson "TodoMvcModel.todo.clear_completed"), ("remove", toJson "TodoMvcModel.todo.remove"),
    ("apply", toJson "TodoMvcModel.apply"),
    ("clearSelector", toJson ".clear-completed"), ("destroySelector", toJson ".destroy")
  ]).compress ++ "\n"
  if mode == some "emit" then
    liftIO (IO.FS.writeFile witness expected)
  else
    unless (← liftIO (IO.FS.readBinFile witness)) == expected.toUTF8 do
      throwError "Click witness differs from exact checked source roles"

#print axioms original_click_binding
#print axioms AeneasTodoClick.target_id_exact
#print axioms AeneasTodoClick.clear_precedes_destroy
#print axioms AeneasTodoClick.present_id_removes_before_render

end AeneasTodoLiveClickReplay
