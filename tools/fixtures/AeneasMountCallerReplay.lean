import TodoDomLinked
import Lean

set_option Aeneas.customDoElab false

namespace AeneasMountCallerReplay
open Aeneas.Std TodoMvcModel

private noncomputable def storage : Result todo.Model := do
  let saved ← dom_read_json (toStr "todos-rust-llbc")
  match saved with
  | none => todo.new_model
  | some snapshot => todo.restore snapshot

private noncomputable def beforeRegistration (model : todo.Model) : Result (todo.Model × js_dom.Element) := do
  let routed ← route model
  view.install
  apply { model := routed, editing := none, listeners := alloc.vec.Vec.new js_dom.Listener } false
  let input ← view.required (toStr ".new-todo")
  js_dom.Element.focus input
  let target ← view.required (toStr ".todoapp")
  pure (routed, target)

theorem original_mount_caller :
    ∃ registers : todo.Model → js_dom.Element → Result App,
      mount = Aeneas.Std.bind storage (fun model =>
        Aeneas.Std.bind (beforeRegistration model) (fun args => registers args.1 args.2)) := by
  refine ⟨?registers, ?same⟩
  case same =>
    rw [mount.eq_def]
    simp only [storage, beforeRegistration, Aeneas.Std.bind_tc_eq, Aeneas.Std.pure_tc_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    rfl

open Lean Elab Command

run_cmd
  let some artifacts ← liftIO (IO.getEnv "AENEAS_MOUNT_CALLER_ARTIFACTS")
    | throwError "missing mount caller artifacts"
  let some witness ← liftIO (IO.getEnv "AENEAS_MOUNT_CALLER_WITNESS")
    | throwError "missing mount caller witness"
  let mode ← liftIO (IO.getEnv "AENEAS_MOUNT_CALLER_MODE")
  let header ← do
    match Json.parse (← liftIO (IO.FS.readFile artifacts)) with
    | .ok header => pure header
    | .error error => throwError error
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-mount-caller-v1"), ("artifacts", header),
    ("mount", toJson "TodoMvcModel.mount"), ("app", toJson "TodoMvcModel.App"),
    ("model", toJson "TodoMvcModel.todo.Model"), ("element", toJson "TodoMvcModel.js_dom.Element"),
    ("listener", toJson "TodoMvcModel.js_dom.Listener"), ("route", toJson "TodoMvcModel.route"),
    ("install", toJson "TodoMvcModel.view.install"), ("apply", toJson "TodoMvcModel.apply"),
    ("required", toJson "TodoMvcModel.view.required"), ("focus", toJson "TodoMvcModel.js_dom.Element.focus"),
    ("focusSelector", toJson ".new-todo"), ("rootSelector", toJson ".todoapp")
  ]).compress ++ "\n"
  if mode == some "emit" then
    liftIO (IO.FS.writeFile witness expected)
  else
    unless (← liftIO (IO.FS.readBinFile witness)) == expected.toUTF8 do
      throwError "mount caller differs from exact checked witness bytes"
  logInfo "Checked original mount caller order and rooted listener operands"

#print axioms original_mount_caller

end AeneasMountCallerReplay
