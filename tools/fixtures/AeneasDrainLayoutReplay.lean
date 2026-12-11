import TodoDom
import AeneasDrainLayout
open Lean Elab Command

run_cmd do
  let some output ← liftIO (IO.getEnv "AENEAS_DRAIN_LAYOUT")
    | throwError "missing Aeneas drain layout path"
  let layout ← liftTermElabM do
    let plan ← AeneasDrainWitness.check `TodoMvcModel.unmount
      `TodoMvcModel.alloc.vec.Vec.remove `TodoMvcModel.js_dom.dom_unlisten
    AeneasDrainLayout.encode plan
  let mode ← liftIO (IO.getEnv "AENEAS_DRAIN_MODE")
  if mode == some "emit" then
    liftIO (IO.FS.writeFile output layout)
  else
    let observed ← liftIO (IO.FS.readBinFile output)
    unless observed == layout.toUTF8 do
      throwError "Aeneas drain public layout differs from exact checked bytes"
  logInfo "Checked actual Aeneas drain public declaration layout"
