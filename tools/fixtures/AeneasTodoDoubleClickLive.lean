import AeneasTodoClosestCaller
import DoubleClickSource

set_option Aeneas.customDoElab false

namespace AeneasTodoDoubleClickLive
open Aeneas.Std TodoMvcModel

theorem apply_false_is_render (app : App) :
    apply app false = view.render app.model app.editing := by
  rw [apply.eq_def]
  simp

-- This is the pure extraction. The live effects below explicitly supply the
-- post-host App observations for the same render arguments.
theorem edit_passes_projected_arguments (app : App) (event : js_dom.Event) (id : Option U32)
    (matched : TodoMvcModel.«matches» event AeneasTodoClosestCaller.label = .ok true)
    (target : target_id event = .ok id) :
    begin_edit app event = (do
      view.render app.model id
      .ok { app with editing := id }) := by
  unfold AeneasTodoClosestCaller.label at matched
  rw [AeneasTodoBeginEdit.apply_observes_updated_editing _ _ _ matched target]
  rw [apply_false_is_render]

theorem emitted_selected_edit_passes_render_arguments (app : App) (event : js_dom.Event)
    (id : Option U32)
    (matched : TodoMvcModel.«matches» event AeneasTodoClosestCaller.label = .ok true)
    (target : target_id event = .ok id) :
    AeneasScalar.evalCalls AeneasCallsArtifact.calls
        [AeneasCallsArtifact.encodeRecord0 app, AeneasCallsArtifact.encodeRecord4 event] []
        AeneasCallsArtifact.program0 =
      (do
        view.render app.model id
        .ok (AeneasCallsArtifact.encodeRecord0 { app with editing := id })) := by
  rw [AeneasCallsArtifact.source_eq0, edit_passes_projected_arguments _ _ _ matched target]
  simp [bind_tc_eq, Aeneas.Std.bind_assoc, pure_tc_eq]

abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def thenEffect (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β := fun state =>
  match first state with
  | (.error error, after) => (.error error, after)
  | (.ok value, after) => next value after

/-- The read-only borrow of the App keeps its identity. Both field observations
are explicit effects on that same App, in the renderer's argument order. -/
def liveDoubleClick (label : Effect σ ε Bool) (target : Effect σ ε (Option U32))
    (writeEditing : Option U32 → Effect σ ε Unit) (model : Effect σ ε Model)
    (editing : Effect σ ε Editing) (render : Model → Editing → Effect σ ε Unit) :
    Effect σ ε Unit :=
  thenEffect label fun selected => if selected then
    thenEffect target fun id =>
    thenEffect (writeEditing id) fun () =>
    thenEffect model fun receiver => thenEffect editing (render receiver)
  else fun state => (.ok (), state)

theorem target_or_write_failure_precedes_projection
    (label : Effect σ ε Bool) (target : Effect σ ε (Option U32))
    (writeEditing : Option U32 → Effect σ ε Unit) (model : Effect σ ε Model)
    (editing : Effect σ ε Editing) (render : Model → Editing → Effect σ ε Unit)
    (initial afterLabel committed : σ) (error : ε)
    (hit : label initial = (.ok true, afterLabel))
    (failed : thenEffect target writeEditing afterLabel = (.error error, committed)) :
    liveDoubleClick label target writeEditing model editing render initial = (.error error, committed) := by
  cases read : target afterLabel with
  | mk result afterTarget =>
    cases result <;> simp_all [liveDoubleClick, thenEffect]

theorem render_uses_fresh_model_and_keeps_its_failure
    (label : Effect σ ε Bool) (target : Effect σ ε (Option U32))
    (writeEditing : Option U32 → Effect σ ε Unit) (model : Effect σ ε Model)
    (editing : Effect σ ε Editing) (render : Model → Editing → Effect σ ε Unit)
    (initial afterLabel afterTarget afterWrite afterModel beforeRender committed : σ)
    (id : Option U32) (receiver : Model) (observed : Editing) (error : ε)
    (hit : label initial = (.ok true, afterLabel))
    (found : target afterLabel = (.ok id, afterTarget))
    (written : writeEditing id afterTarget = (.ok (), afterWrite))
    (captured : model afterWrite = (.ok receiver, afterModel))
    (observedEditing : editing afterModel = (.ok observed, beforeRender))
    (failed : render receiver observed beforeRender = (.error error, committed)) :
    liveDoubleClick label target writeEditing model editing render initial = (.error error, committed) := by
  simp [liveDoubleClick, thenEffect, hit, found, written, captured, observedEditing, failed]

abbrev ReplayState := Nat × Option U32

def replayWithThrow : Effect ReplayState Nat Unit :=
  liveDoubleClick
    (fun state => (.ok true, (10, state.2)))
    (fun state => (.ok (some 3#u32), (20, state.2)))
    (fun id _ => (.ok (), (30, id)))
    (fun state => (.ok state.1, state))
    (fun state => (.ok state.2, (31, state.2)))
    (fun captured _ state => (.error captured, state))

theorem replay_keeps_fresh_capture_and_editing :
    replayWithThrow (0, none) = (.error 30, (31, some 3#u32)) := rfl

#print axioms apply_false_is_render
#print axioms edit_passes_projected_arguments
#print axioms emitted_selected_edit_passes_render_arguments
#print axioms target_or_write_failure_precedes_projection
#print axioms render_uses_fresh_model_and_keeps_its_failure
#print axioms replay_keeps_fresh_capture_and_editing

end AeneasTodoDoubleClickLive
