import AeneasTodoChangeSetAll
import AeneasTodoApplyWrite

set_option Aeneas.customDoElab false

namespace AeneasTodoChangeApply
open Aeneas.Std TodoMvcModel
open AeneasTodoApplyWrite

noncomputable def sourceApply (app : App) (save : Bool) : Result Unit :=
  if save then (do
    let payload ← todo.snapshot app.model
    dom_write_json rustKey payload
    view.render app.model app.editing)
  else view.render app.model app.editing

theorem apply_source_eq (app : App) (save : Bool) : apply app save = sourceApply app save := by
  cases save with
  | false => exact source_apply_without_save app
  | true => exact source_apply_with_save app

theorem original_selected_change (app : App) (handle : U32) (element : js_dom.Element)
    (selected : js_dom.Event.closest { raw := handle } AeneasTodoChangeSetAll.selector = .ok (some element)) :
    on_event app 1#u32 handle = (do
      let completed ← js_dom.dom_checked element.raw
      let (changed, model) ← todo.set_all app.model completed
      sourceApply { app with model } changed
      .ok { app with model }) := by
  rw [AeneasTodoChangeSetAll.selected_source _ _ _ selected]
  simp only [apply_source_eq]

def liveChange (capture : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (model : Effect σ ε Model)
    (editing : Effect σ ε Editing) (snapshot : Model → Effect σ ε Saved)
    (write : String → Saved → Effect σ ε Unit) (render : Model → Editing → Effect σ ε Unit) :
    Effect σ ε Unit :=
  thenEffect capture fun target =>
  thenEffect checked fun completed =>
  thenEffect (mutate target completed) fun changed =>
    liveApply changed model editing snapshot write render

theorem live_apply_receives_post_mutation_state
    (capture : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (model : Effect σ ε Model)
    (editing : Effect σ ε Editing) (snapshot : Model → Effect σ ε Saved)
    (write : String → Saved → Effect σ ε Unit) (render : Model → Editing → Effect σ ε Unit)
    (initial afterCapture beforeMutation afterMutation : σ) (captured : Model) (completed changed : Bool)
    (observed : capture initial = (.ok captured, afterCapture))
    (got : checked afterCapture = (.ok completed, beforeMutation))
    (wrote : mutate captured completed beforeMutation = (.ok changed, afterMutation)) :
    liveChange capture checked mutate model editing snapshot write render initial =
      liveApply changed model editing snapshot write render afterMutation := by
  simp [liveChange, thenEffect, observed, got, wrote]

open Lean Elab Command Meta in
run_cmd do
  let (saveField, editingField) ← liftTermElabM do
    let some app := getStructureInfo? (← getEnv) ``App
      | throwError "expected the original App layout"
    let some saveField := app.fieldNames.findIdx? (· == `model)
      | throwError "expected the original App model projection"
    let some editingField := app.fieldNames.findIdx? (· == `editing)
      | throwError "expected the original App editing projection"
    return (saveField, editingField)
  let data := Json.mkObj [
    ("format", toJson "aeneas-live-change-apply-v1"),
    ("root", toJson (``on_event).toString),
    ("change", toJson (``change).toString),
    ("apply", toJson (``apply).toString),
    ("tag", toJson (Discriminant.read_discriminant Action.Change : U32).val),
    ("app", toJson (``App).toString),
    ("modelField", toJson saveField), ("editingField", toJson editingField),
    ("snapshot", toJson (``todo.snapshot).toString),
    ("write", toJson (``dom_write_json).toString),
    ("render", toJson (``view.render).toString),
    ("key", toJson storageKey)]
  let role := data.compress
  let serializedHeader := "{\"role\":" ++ role ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `applyRoleHeader) : String := $(quote serializedHeader)))
  liftIO <| IO.FS.writeFile "apply-role.json" (role ++ "\n")
  logInfo "Checked the original Change continuation and the exact Apply role"

def witnessParts (artifacts : String) : String × String × String :=
  (applyRoleHeader, artifacts, "}\n")

def witnessDocument (artifacts : String) : String :=
  AeneasTodoLiveSetAll.joinParts (witnessParts artifacts)

#print axioms apply_source_eq
#print axioms original_selected_change
#print axioms live_apply_receives_post_mutation_state

end AeneasTodoChangeApply
