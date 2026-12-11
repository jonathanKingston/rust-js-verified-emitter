import TodoDomLinked
import Lean

set_option Aeneas.customDoElab false
namespace AeneasMountOwnedReplay
open Aeneas.Std TodoMvcModel

private noncomputable def readModel : Result todo.Model := do
  let saved ← dom_read_json (toStr "todos-rust-llbc")
  match saved with
  | none => todo.new_model
  | some snapshot => todo.restore snapshot

private noncomputable def routeFilter : Result todo.Filter := do
  let hash ← js_dom.dom_hash
  let value ← TodoMvcModel.alloc.string.String.as_str hash
  let active ← js_dom.dom_text_eq value (toStr "#/active")
  if active then pure todo.Filter.Active
  else
    let completed ← js_dom.dom_text_eq value (toStr "#/completed")
    if completed then pure todo.Filter.Completed else pure todo.Filter.All

theorem route_scalar_hosts (model : todo.Model) :
    route model = Aeneas.Std.bind routeFilter (fun filter => .ok { model with filter }) := by
  rw [route.eq_def]
  simp only [routeFilter, js_dom.hash.eq_def, js_dom.text_eq.eq_def, todo.set_filter.eq_def,
    Aeneas.Std.bind_tc_eq, Aeneas.Std.pure_tc_eq, Aeneas.Std.bind_assoc]

/-- Routing passes the original task vector to any continuation observing it. -/
theorem route_keeps_tasks {α : Type} (model : todo.Model)
    (observe : alloc.vec.Vec todo.Task → Result α) :
    Aeneas.Std.bind (route model) (fun routed => observe routed.tasks) =
      Aeneas.Std.bind routeFilter (fun _ => observe model.tasks) := by
  rw [route_scalar_hosts]
  simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]

theorem constructor_starts_empty (model : todo.Model) (success : todo.new_model = .ok model) :
    model.tasks.val.length = 0 := by
  rw [todo.new_model.eq_def] at success
  cases Result.ok_injective success
  rfl

theorem required_scalar_query (selector : Str) :
    view.required selector =
      Aeneas.Std.bind
        (Aeneas.Std.bind (js_dom.dom_query 0#u32 selector) js_dom.optional_element)
        (fun element => match element with
          | none => .fail .panic
          | some node => .ok node) := by
  rw [view.required.eq_def, js_dom.query.eq_def]
  rfl

theorem install_scalar_hosts :
    ∃ html : Str, view.install = Aeneas.Std.bind (view.required (toStr "#app"))
      (fun node => js_dom.dom_html node.raw html) := by
  refine ⟨?html, ?same⟩
  case same =>
    rw [view.install.eq_def]
    simp only [js_dom.Element.set_markup.eq_def]
    rfl

theorem original_first_view :
    ∃ afterView : todo.Model → todo.View → Result App,
      mount = Aeneas.Std.bind readModel (fun model =>
        Aeneas.Std.bind (route model) (fun routed =>
          Aeneas.Std.bind view.install (fun _ =>
            Aeneas.Std.bind (todo.view routed) (afterView routed)))) := by
  refine ⟨?resume, ?same⟩
  case same =>
    rw [mount.eq_def]
    simp only [readModel, apply.eq_def, view.render.eq_def, Bool.false_eq_true,
      ↓reduceIte, Aeneas.Std.bind_tc_eq,
      Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
    rfl

#print axioms route_scalar_hosts
#print axioms route_keeps_tasks
#print axioms constructor_starts_empty
#print axioms required_scalar_query
#print axioms install_scalar_hosts
#print axioms original_first_view
end AeneasMountOwnedReplay

open Lean Elab Command in
run_cmd
  let some artifactPath ← liftIO (IO.getEnv "AENEAS_MOUNT_OWNED_ARTIFACTS")
    | throwError "missing original mount ownership artifacts"
  let some witnessPath ← liftIO (IO.getEnv "AENEAS_MOUNT_OWNED_WITNESS")
    | throwError "missing mount ownership witness path"
  let header ← do
    match Json.parse (← liftIO (IO.FS.readFile artifactPath)) with
    | .ok header => pure header
    | .error error => throwError error
  let expected := (Json.mkObj [
    ("format", toJson "aeneas-owned-first-render-v1"), ("artifacts", header),
    ("mount", toJson "TodoMvcModel.mount"), ("render", toJson "TodoMvcModel.view.render"),
    ("firstView", toJson "TodoMvcModel.todo.view"),
    ("routeHosts", toJson ["dom_hash", "dom_text_eq"]),
    ("installHosts", toJson ["dom_query", "dom_html"]),
    ("save", toJson false)
  ]).compress ++ "\n"
  if (← liftIO (IO.getEnv "AENEAS_MOUNT_OWNED_MODE")) == some "emit" then
    liftIO (IO.FS.writeFile witnessPath expected)
  else
    unless (← liftIO (IO.FS.readBinFile witnessPath)) == expected.toUTF8 do
      throwError "mount ownership witness differs from exact checked bytes"
  logInfo "Checked original first render and scalar-only route and install operands"
