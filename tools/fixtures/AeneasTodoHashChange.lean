import AeneasTodoEventPrefix

set_option Aeneas.customDoElab false

namespace AeneasTodoHashChange
open Aeneas.Std TodoMvcModel

theorem hash_tag : (Discriminant.read_discriminant Action.HashChange : U32) = 6#u32 := rfl

-- The source extraction carries values. The App with cleared editing exists
-- in the apply continuation only after route has produced its new Model.
theorem source_hash_change (app : App) (handle : U32) :
    on_event app 6#u32 handle =
      Aeneas.Std.bind (route app.model) (fun model =>
        Aeneas.Std.bind (view.render model none) (fun _ =>
          .ok { app with model, editing := none })) := by
  rw [← hash_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  change (Aeneas.Std.bind (route app.model) fun model =>
    Aeneas.Std.bind (apply { app with model, editing := none } false) (fun _ =>
      .ok { app with model, editing := none })) = _
  simp [TodoMvcModel.apply.eq_def]

theorem source_route_failure_skips_render (app : App) (handle : U32) (error : Error)
    (failed : route app.model = .fail error) : on_event app 6#u32 handle = .fail error := by
  simp [source_hash_change, failed]

theorem source_render_failure_returns_no_app (app : App) (handle : U32) (model : todo.Model)
    (error : Error) (routed : route app.model = .ok model)
    (failed : view.render model none = .fail error) : on_event app 6#u32 handle = .fail error := by
  simp [source_hash_change, routed, failed]

theorem source_success_keeps_original_listeners (app : App) (handle : U32) (model : todo.Model)
    (routed : route app.model = .ok model) (rendered : view.render model none = .ok ()) :
    on_event app 6#u32 handle = .ok { model, editing := none, listeners := app.listeners } := by
  simp [source_hash_change, routed, rendered]

-- Separately model the live schedule supplied by the original Rust loan
-- witness. The state is caller-owned, and errors carry their original token.
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

private def thenEffect (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β := fun initial =>
  match first initial with
  | (.error error, observed) => (.error error, observed)
  | (.ok value, observed) => next value observed

def liveHashChange (clear : Effect σ ε Unit) (capture : Effect σ ε Model)
    (routeModel : Model → Effect σ ε Unit) (applyParent : Bool → Effect σ ε Unit) : Effect σ ε Unit :=
  thenEffect clear fun () => thenEffect capture fun model =>
    thenEffect (routeModel model) fun () => applyParent false

theorem live_capture_failure_keeps_clear (clear : Effect σ ε Unit) (capture : Effect σ ε Model)
    (routeModel : Model → Effect σ ε Unit) (applyParent : Bool → Effect σ ε Unit)
    (initial cleared : σ) (error : ε) (wrote : clear initial = (.ok (), cleared))
    (readError : capture cleared = (.error error, cleared)) :
    liveHashChange clear capture routeModel applyParent initial = (.error error, cleared) := by
  simp [liveHashChange, thenEffect, wrote, readError]

theorem live_route_failure_skips_apply (clear : Effect σ ε Unit) (capture : Effect σ ε Model)
    (routeModel : Model → Effect σ ε Unit) (applyParent : Bool → Effect σ ε Unit)
    (initial cleared captured failed : σ) (model : Model) (error : ε)
    (wrote : clear initial = (.ok (), cleared)) (read : capture cleared = (.ok model, captured))
    (routeError : routeModel model captured = (.error error, failed)) :
    liveHashChange clear capture routeModel applyParent initial = (.error error, failed) := by
  simp [liveHashChange, thenEffect, wrote, read, routeError]

theorem live_apply_starts_after_route_with_save_false (clear : Effect σ ε Unit)
    (capture : Effect σ ε Model) (routeModel : Model → Effect σ ε Unit)
    (applyParent : Bool → Effect σ ε Unit) (initial cleared captured routed : σ) (model : Model)
    (wrote : clear initial = (.ok (), cleared)) (read : capture cleared = (.ok model, captured))
    (updated : routeModel model captured = (.ok (), routed)) :
    liveHashChange clear capture routeModel applyParent initial = applyParent false routed := by
  simp [liveHashChange, thenEffect, wrote, read, updated]

#print axioms hash_tag
#print axioms source_hash_change
#print axioms source_route_failure_skips_render
#print axioms source_render_failure_returns_no_app
#print axioms source_success_keeps_original_listeners
#print axioms live_capture_failure_keeps_clear
#print axioms live_route_failure_skips_apply
#print axioms live_apply_starts_after_route_with_save_false

end AeneasTodoHashChange

#eval IO.println "Checked exact HashChange functional result and conditional live effect order"
