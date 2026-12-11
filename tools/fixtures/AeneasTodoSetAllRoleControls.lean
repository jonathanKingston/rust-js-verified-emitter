import TodoDomLinked
import AeneasLiveSetAllWitness
set_option Aeneas.customDoElab false
open Lean Meta Elab Command TodoMvcModel

private def check (owner loopDecl bodyDecl vectorField boolField : Name) : MetaM Json :=
  AeneasLiveSetAllWitness.check owner ``todo.set_all loopDecl bodyDecl
    ``todo.Model ``todo.Task vectorField boolField

private def refuse (probe : MetaM Json) (diagnostic : String) : MetaM Unit := do
  let rejected ← try
    let _ ← probe
    pure false
  catch error =>
    pure ((← error.toMessageData.toString).startsWith diagnostic)
  unless rejected do throwError "Set All accepted a stale role or gave a different diagnostic: {diagnostic}"

run_cmd liftTermElabM do
  refuse (check `Other ``todo.set_all_loop ``todo.set_all_loop.body `tasks `done)
    "Set All declaration has a different source owner"
  refuse (check `TodoDomLinked ``todo.clear_completed_loop ``todo.set_all_loop.body `tasks `done)
    "Set All loop callee, operands, or zero cursor differ"
  refuse (check `TodoDomLinked ``todo.set_all_loop ``todo.clear_completed_loop.body `tasks `done)
    "Set All loop body callee or captured operands differ"
  refuse (check `TodoDomLinked ``todo.set_all_loop ``todo.set_all_loop.body `next_id `done)
    "Set All receiver must project the original vector and row types"
  refuse (check `TodoDomLinked ``todo.set_all_loop ``todo.set_all_loop.body `tasks `id)
    "Set All row update must use the original Bool field"
  logInfo "Refused five stale Set All source roles"
