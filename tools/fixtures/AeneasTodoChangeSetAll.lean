import AeneasTodoEventPrefix
import AeneasTodoLiveSetAll
import AeneasBorrowedText

set_option Aeneas.customDoElab false

namespace AeneasTodoChangeSetAll
open Aeneas.Std TodoMvcModel

def selector : Str := toStr ".toggle-all"

theorem selector_bytes :
    (Slice.val selector).map (fun byte => byte.val) =
      [46, 116, 111, 103, 103, 108, 101, 45, 97, 108, 108] := by
  unfold selector
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

theorem change_tag : (Discriminant.read_discriminant Action.Change : U32) = 1#u32 := rfl

theorem selected_source (app : App) (handle : U32) (element : js_dom.Element)
    (selected : js_dom.Event.closest { raw := handle } selector = .ok (some element)) :
    on_event app 1#u32 handle = (do
      let completed ← js_dom.dom_checked element.raw
      let (changed, model) ← todo.set_all app.model completed
      apply { app with model } changed
      .ok { app with model }) := by
  rw [← change_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  change change app { raw := handle } = _
  rw [change.eq_def]
  unfold selector at selected
  simp only [selected, bind_ok, js_dom.Element.checked.eq_def, bind_tc_eq]
  rfl

abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

private def thenEffect (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β := fun state =>
  match first state with
  | (.error error, after) => (.error error, after)
  | (.ok value, after) => next value after

-- The Rust mutable receiver lives across the checked host read. Apply borrows
-- the App again after mutation and projects a model again after saving.
def selectedLive (capture : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (model : Effect σ ε Model)
    (save : Model → Effect σ ε Unit) (render : Model → Effect σ ε Unit) : Effect σ ε Unit :=
  thenEffect capture fun target =>
  thenEffect checked fun completed =>
  thenEffect (mutate target completed) fun changed =>
    if changed then
      thenEffect model fun current =>
      thenEffect (save current) fun () => thenEffect model render
    else thenEffect model render

theorem checked_failure_stops_before_mutation
    (capture model : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (save render : Model → Effect σ ε Unit)
    (initial afterCapture committed : σ) (captured : Model) (error : ε)
    (read : capture initial = (.ok captured, afterCapture))
    (failed : checked afterCapture = (.error error, committed)) :
    selectedLive capture checked mutate model save render initial = (.error error, committed) := by
  simp [selectedLive, thenEffect, read, failed]

theorem mutation_failure_retains_earlier_effects
    (capture model : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (save render : Model → Effect σ ε Unit)
    (initial afterCapture beforeWrite committed : σ) (captured : Model) (completed : Bool) (error : ε)
    (read : capture initial = (.ok captured, afterCapture))
    (got : checked afterCapture = (.ok completed, beforeWrite))
    (failed : mutate captured completed beforeWrite = (.error error, committed)) :
    selectedLive capture checked mutate model save render initial = (.error error, committed) := by
  simp [selectedLive, thenEffect, read, got, failed]

theorem changed_rereads_after_save_and_retains_render_failure
    (capture model : Effect σ ε Model) (checked : Effect σ ε Bool)
    (mutate : Model → Bool → Effect σ ε Bool) (save render : Model → Effect σ ε Unit)
    (initial afterCapture beforeWrite afterWrite beforeSave afterSave beforeRender committed : σ)
    (target toSave toRender : Model) (completed : Bool) (error : ε)
    (read : capture initial = (.ok target, afterCapture))
    (got : checked afterCapture = (.ok completed, beforeWrite))
    (wrote : mutate target completed beforeWrite = (.ok true, afterWrite))
    (freshSave : model afterWrite = (.ok toSave, beforeSave))
    (saved : save toSave beforeSave = (.ok (), afterSave))
    (freshRender : model afterSave = (.ok toRender, beforeRender))
    (failed : render toRender beforeRender = (.error error, committed)) :
    selectedLive capture checked mutate model save render initial = (.error error, committed) := by
  simp [selectedLive, thenEffect, read, got, wrote, freshSave, saved, freshRender, failed]

open Lean Elab Command in
run_cmd do
  let data := Json.mkObj [
    ("format", toJson "aeneas-change-set-all-v1"),
    ("root", toJson (``on_event).toString),
    ("tag", toJson ((Discriminant.read_discriminant Action.Change : U32).val)),
    ("caller", toJson (``change).toString),
    ("closest", toJson (``js_dom.Event.closest).toString),
    ("selector", toJson (".toggle-all".toUTF8.data.map UInt8.toNat)),
    ("checked", toJson (``js_dom.dom_checked).toString),
    ("mutation", toJson (``todo.set_all).toString),
    ("apply", toJson (``apply).toString)]
  let role := data.compress
  let serializedHeader := "{\"role\":" ++ role ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `siteHeader) : String := $(quote serializedHeader)))
  liftIO <| IO.FS.writeFile "change-roles.json" (role ++ "\n")
  logInfo "Checked the unchanged Change selector and Set All callee"

def witnessParts (artifacts : String) : String × String × String :=
  (siteHeader, artifacts, "}\n")

def witnessDocument (artifacts : String) : String :=
  AeneasTodoLiveSetAll.joinParts (witnessParts artifacts)

#print axioms selector_bytes
#print axioms selected_source
#print axioms checked_failure_stops_before_mutation
#print axioms mutation_failure_retains_earlier_effects
#print axioms changed_rereads_after_save_and_retains_render_failure

end AeneasTodoChangeSetAll
