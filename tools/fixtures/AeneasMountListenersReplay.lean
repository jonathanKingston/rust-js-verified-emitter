import TodoDom
import AeneasMountListeners
open Lean Elab Command

run_cmd do
  let some artifacts ← liftIO (IO.getEnv "AENEAS_MOUNT_ARTIFACTS")
    | throwError "missing Aeneas mount artifacts"
  let some output ← liftIO (IO.getEnv "AENEAS_MOUNT_LISTENERS")
    | throwError "missing Aeneas listener witness path"
  let mode ← liftIO (IO.getEnv "AENEAS_MOUNT_MODE")
  let header ← do
    let text ← liftIO (IO.FS.readFile artifacts)
    match Json.parse text with
    | .ok header => pure header
    | .error error => throwError error
  let source : AeneasMountListeners.Authorities :=
    ⟨`TodoMvcModel.apply, `TodoMvcModel.view.required, `TodoMvcModel.js_dom.Element.focus,
     `TodoMvcModel.Action.code, `TodoMvcModel.js_dom.Element.listen,
     if mode == some "wrong-window" then `TodoMvcModel.js_dom.Element.listen
     else `TodoMvcModel.js_dom.listen_window, `TodoMvcModel.js_dom.dom_listen⟩
  let plan ← liftTermElabM (AeneasMountListeners.check `TodoMvcModel.mount source)
  let expected := plan.encode header
  if mode == some "emit" then
    liftIO (IO.FS.writeFile output expected)
  else
    let actual ← liftIO (IO.FS.readBinFile output)
    unless actual == expected.toUTF8 do
      throwError "Aeneas mount listener witness differs from exact checked bytes"
  logInfo "Checked original mount registrations, appends, and App return"
