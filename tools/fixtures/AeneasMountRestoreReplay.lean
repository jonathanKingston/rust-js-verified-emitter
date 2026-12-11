import TodoDomLinked
import Lean

set_option Aeneas.customDoElab false

namespace AeneasMountRestoreReplay
open Aeneas.Std TodoMvcModel

private abbrev key : Str := toStr "todos-rust-llbc"

private noncomputable def selectModel : Option todo.Snapshot → Result todo.Model
  | none => todo.new_model
  | some saved => todo.restore saved

theorem original_mount_storage_edge :
    ∃ afterRoute : todo.Model → Result App,
      mount =
        Aeneas.Std.bind (dom_read_json key) (fun saved =>
          Aeneas.Std.bind (selectModel saved) (fun model =>
            Aeneas.Std.bind (route model) afterRoute)) := by
  refine ⟨?resume, ?same⟩
  case same =>
    rw [mount.eq_def]
    rfl

theorem storage_key_bytes (bound : "todos-rust-llbc".toByteArray.size ≤ U32.max) :
    (Slice.val (toStr "todos-rust-llbc" bound)).map (fun byte => byte.val) =
      [116, 111, 100, 111, 115, 45, 114, 117, 115, 116, 45, 108, 108, 98, 99] := by
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

open Lean Elab Command Meta

run_cmd
  let some artifacts ← liftIO (IO.getEnv "AENEAS_RESTORE_ARTIFACTS")
    | throwError "missing mount restore artifacts"
  let some witness ← liftIO (IO.getEnv "AENEAS_RESTORE_WITNESS")
    | throwError "missing mount restore witness"
  let mode ← liftIO (IO.getEnv "AENEAS_RESTORE_MODE")
  let header ← do
    match Json.parse (← liftIO (IO.FS.readFile artifacts)) with
    | .ok header => pure header
    | .error error => throwError error
  liftTermElabM do
    let .axiomInfo info ← getConstInfo `TodoMvcModel.dom_read_json
      | throwError "mount restore needs the original opaque reader"
    let expected ← Lean.Elab.Term.elabType (← `(Str → Result (Option todo.Snapshot)))
    unless ← isDefEq info.type expected do throwError "mount restore reader signature differs"
    let some body := (← getConstInfo `TodoMvcModel.mount).value?
      | throwError "missing original mount declaration"
    let some read := body.find? (fun term => term.isAppOfArity ``TodoMvcModel.dom_read_json 1)
      | throwError "missing original mount read"
    let original := read.getAppArgs[0]!
    unless original.isAppOfArity ``toStr 2 && original.getAppArgs[0]! == mkStrLit "todos-rust-llbc" do
      throwError "mount restore key differs"
    let proven ← mkAppM ``storage_key_bytes #[original.getAppArgs[1]!]
    unless (← inferType proven).find? (· == original) |>.isSome do
      throwError "mount restore key byte proof differs"
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-live-restore-prefix-v1"), ("artifacts", header),
    ("mount", toJson "TodoMvcModel.mount"), ("reader", toJson "TodoMvcModel.dom_read_json"),
    ("restore", toJson "TodoMvcModel.todo.restore"), ("empty", toJson "TodoMvcModel.todo.new_model"),
    ("snapshot", toJson "TodoMvcModel.todo.Snapshot"), ("model", toJson "TodoMvcModel.todo.Model"),
    ("key", toJson "todos-rust-llbc")
  ]).compress ++ "\n"
  if mode == some "emit" then
    liftIO (IO.FS.writeFile witness expected)
  else
    unless (← liftIO (IO.FS.readBinFile witness)) == expected.toUTF8 do
      throwError "mount restore differs from exact checked witness bytes"
  logInfo "Checked original Aeneas storage dispatch, key, and route operand"

#print axioms original_mount_storage_edge
#print axioms storage_key_bytes

end AeneasMountRestoreReplay
