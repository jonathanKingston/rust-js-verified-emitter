import TodoDom
import AeneasDrainWitness
import AeneasTodoUnmount

open Lean Elab Command Meta
namespace AeneasDrainWitnessReplay

private def envPath (key : String) : IO System.FilePath := do
  let some value ← IO.getEnv key | throw (IO.userError ("missing " ++ key))
  pure (System.FilePath.mk value)

private def artifacts : IO Json := do
  let path ← envPath "AENEAS_DRAIN_ARTIFACTS"
  match Json.parse (← IO.FS.readFile path) with
  | .ok input => pure input
  | .error reason => throw (IO.userError reason)

private def plan (host : Name := `TodoMvcModel.js_dom.dom_unlisten) : MetaM AeneasDrainWitness.Plan :=
  AeneasDrainWitness.check `TodoMvcModel.unmount `TodoMvcModel.alloc.vec.Vec.remove host

run_cmd do
  unless System.Platform.numBits == 64 do
    throwError "drain replay requires the original 64-bit source profile"
  let header ← liftIO artifacts
  let target ← liftIO (envPath "AENEAS_DRAIN_WITNESS")
  let mode ← liftIO (IO.getEnv "AENEAS_DRAIN_MODE")
  if mode == some "swapped-host" then
    let _ ← liftTermElabM (plan `TodoMvcModel.js_dom.dom_remove)
    throwError "forged host unexpectedly passed drain extraction"
  let witness ← liftTermElabM plan
  let expected := witness.encode header
  if mode == some "emit" then
    liftIO (IO.FS.writeFile target expected)
  else
    let received ← liftIO (IO.FS.readBinFile target)
    unless received == expected.toUTF8 do
      throwError "Aeneas drain witness differs from exact checked bytes"
  logInfo "Checked actual Aeneas drain source, loop, body, and authorized removed-row host"

end AeneasDrainWitnessReplay
