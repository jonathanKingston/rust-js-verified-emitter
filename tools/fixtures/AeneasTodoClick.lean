import AeneasTodoEventPrefix

set_option Aeneas.customDoElab false

namespace AeneasTodoClick
open Aeneas.Std TodoMvcModel

def targetId (closest : js_dom.Event → Str → Result (Option js_dom.Element))
    (readId : js_dom.Element → Result U32) (event : js_dom.Event) : Result (Option U32) := do
  match ← closest event (toStr "li[data-id]") with
  | none => .ok none
  | some row =>
    let id ← readId row
    if id = 0#u32 then .ok none else .ok (some id)

theorem target_id_exact (event : js_dom.Event) :
    target_id event = targetId js_dom.Event.closest js_dom.Element.id event := by
  rw [target_id.eq_def, targetId]
  rfl

theorem id_binding (row : js_dom.Element) :
    js_dom.Element.id row = js_dom.dom_get_id row.raw := rfl

theorem absent_row_has_no_id (closest : js_dom.Event → Str → Result (Option js_dom.Element))
    (readId : js_dom.Element → Result U32) (event : js_dom.Event)
    (missing : closest event (toStr "li[data-id]") = .ok none) :
    targetId closest readId event = .ok none := by
  simp [targetId, missing]

theorem present_row_zero_has_no_id (closest : js_dom.Event → Str → Result (Option js_dom.Element))
    (readId : js_dom.Element → Result U32) (event : js_dom.Event) (row : js_dom.Element)
    (found : closest event (toStr "li[data-id]") = .ok (some row))
    (zero : readId row = .ok 0#u32) : targetId closest readId event = .ok none := by
  simp [targetId, found, zero]

theorem present_row_nonzero_passes_original_id (closest : js_dom.Event → Str → Result (Option js_dom.Element))
    (readId : js_dom.Element → Result U32) (event : js_dom.Event) (row : js_dom.Element) (id : U32)
    (found : closest event (toStr "li[data-id]") = .ok (some row))
    (read : readId row = .ok id) (nonzero : id ≠ 0#u32) :
    targetId closest readId event = .ok (some id) := by
  simp [targetId, found, read, nonzero]

structure Hooks where
  matchesSelector : js_dom.Event → Str → Result Bool
  pickId : js_dom.Event → Result (Option U32)
  clear : todo.Model → Result (Bool × todo.Model)
  remove : todo.Model → U32 → Result (Bool × todo.Model)
  render : App → Bool → Result Unit

def runClick (hooks : Hooks) (app : App) (event : js_dom.Event) : Result App :=
  Aeneas.Std.bind (hooks.matchesSelector event (toStr ".clear-completed")) fun matchesClear =>
    if matchesClear then
      Aeneas.Std.bind (hooks.clear app.model) (Aeneas.Std.uncurry fun changed model =>
        Aeneas.Std.bind (hooks.render { app with model } changed) (fun _ => .ok { app with model }))
    else
      Aeneas.Std.bind (hooks.matchesSelector event (toStr ".destroy")) fun matchesDestroy =>
        if matchesDestroy then
          Aeneas.Std.bind (hooks.pickId event) fun target =>
            let update := match target with
              | none => .ok (app, false)
              | some id =>
                Aeneas.Std.bind (hooks.remove app.model id) (Aeneas.Std.uncurry fun changed model =>
                  .ok ({ app with model }, changed))
            Aeneas.Std.bind update (Aeneas.Std.uncurry fun updated changed =>
              Aeneas.Std.bind (hooks.render updated changed) (fun _ => .ok updated))
        else .ok app

noncomputable def original : Hooks where
  matchesSelector := «matches»
  pickId := targetId js_dom.Event.closest js_dom.Element.id
  clear := todo.clear_completed
  remove := todo.remove
  render := apply

theorem click_tag : (Discriminant.read_discriminant Action.Click : U32) = 2#u32 := rfl

theorem source_click (app : App) (handle : U32) :
    on_event app 2#u32 handle = runClick original app { raw := handle } := by
  rw [← click_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  change click app { raw := handle } = _
  rw [click.eq_def]
  simp only [runClick, original, target_id_exact]
  rfl

theorem clear_precedes_destroy (hooks : Hooks) (app : App) (event : js_dom.Event)
    (matched : hooks.matchesSelector event (toStr ".clear-completed") = .ok true) :
    runClick hooks app event =
      Aeneas.Std.bind (hooks.clear app.model) (Aeneas.Std.uncurry fun changed model =>
        Aeneas.Std.bind (hooks.render { app with model } changed) (fun _ => .ok { app with model })) := by
  simp [runClick, matched]

theorem unmatched_is_noop (hooks : Hooks) (app : App) (event : js_dom.Event)
    (noClear : hooks.matchesSelector event (toStr ".clear-completed") = .ok false)
    (noDestroy : hooks.matchesSelector event (toStr ".destroy") = .ok false) :
    runClick hooks app event = .ok app := by
  simp [runClick, noClear, noDestroy]

theorem absent_id_still_renders (hooks : Hooks) (app : App) (event : js_dom.Event)
    (noClear : hooks.matchesSelector event (toStr ".clear-completed") = .ok false)
    (destroy : hooks.matchesSelector event (toStr ".destroy") = .ok true)
    (missing : hooks.pickId event = .ok none) :
    runClick hooks app event = Aeneas.Std.bind (hooks.render app false) (fun _ => .ok app) := by
  simp [runClick, noClear, destroy, missing, Aeneas.Std.uncurry]

theorem present_id_removes_before_render (hooks : Hooks) (app : App) (event : js_dom.Event) (id : U32)
    (noClear : hooks.matchesSelector event (toStr ".clear-completed") = .ok false)
    (destroy : hooks.matchesSelector event (toStr ".destroy") = .ok true)
    (found : hooks.pickId event = .ok (some id)) :
    runClick hooks app event =
      Aeneas.Std.bind (hooks.remove app.model id) (fun (changed, model) =>
        Aeneas.Std.bind (hooks.render { app with model } changed) (fun _ => .ok { app with model })) := by
  simp [runClick, noClear, destroy, found, Aeneas.Std.uncurry]

#print axioms target_id_exact
#print axioms id_binding
#print axioms absent_row_has_no_id
#print axioms present_row_zero_has_no_id
#print axioms present_row_nonzero_passes_original_id
#print axioms source_click
#print axioms clear_precedes_destroy
#print axioms unmatched_is_noop
#print axioms absent_id_still_renders
#print axioms present_id_removes_before_render

end AeneasTodoClick

#eval IO.println "Checked original Click precedence and exact clear/remove/apply handoff"
