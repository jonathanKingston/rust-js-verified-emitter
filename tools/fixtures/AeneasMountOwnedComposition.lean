import AeneasTodoOwnedCopyEntrypoints
import AeneasMountOwnedReplay

set_option Aeneas.customDoElab false

namespace AeneasMountOwnedComposition
open Aeneas.Std TodoMvcModel AeneasScalar AeneasCallsArtifact AeneasMountOwnedReplay

abbrev OwnedModel := { model : todo.Model // model.tasks.val.length ≤ U32.max }

def routedModel (owned : OwnedModel) (filter : todo.Filter) : todo.Model :=
  { owned.val with filter }

theorem view_loop_callee (arguments : List Value) :
    ownedLoopBodies "TodoMvcModel.todo.view_loop" arguments =
      evalCalls calls arguments [] program31 := rfl

theorem snapshot_loop_callee (arguments : List Value) :
    ownedLoopBodies "TodoMvcModel.todo.snapshot_loop" arguments =
      evalCalls calls arguments [] program20 := rfl

theorem first_view_under_owned_route (width : System.Platform.numBits = 64)
    (model : OwnedModel) (filter : todo.Filter) :
    evalCalls ownedLoopBodies [encodeRecord1 (routedModel model filter)] [] program21 =
      (do return encodeRecord8 (← todo.view (routedModel model filter))) :=
  owned_view_from_empty (routedModel model filter) width model.property

/-- The owned storage cut is supplied by the app's approved storage refinement.
    This theorem composes the original caller and the exact first-view body. -/
theorem mount_owned_view_cut (width : System.Platform.numBits = 64)
    (readOwned : Result OwnedModel)
    (storageCut : Aeneas.Std.bind readOwned (fun owned => .ok owned.val) = readModel) :
    ∃ continueMount : todo.Model → todo.View → Result App,
      mount = Aeneas.Std.bind readOwned (fun owned =>
        Aeneas.Std.bind routeFilter (fun filter =>
          Aeneas.Std.bind view.install (fun _ =>
            Aeneas.Std.bind (todo.view (routedModel owned filter))
              (continueMount (routedModel owned filter))))) ∧
      ∀ owned filter,
        evalCalls ownedLoopBodies [encodeRecord1 (routedModel owned filter)] [] program21 =
          (do return encodeRecord8 (← todo.view (routedModel owned filter))) := by
  obtain ⟨continueMount, source⟩ := original_first_view
  refine ⟨continueMount, ?_, first_view_under_owned_route width⟩
  rw [source, ← storageCut]
  simp only [route_scalar_hosts, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rfl

theorem install_failure_skips_view (error : Aeneas.Std.Error)
    (failed : view.install = .fail error) :
    mount = Aeneas.Std.bind readModel (fun model =>
      Aeneas.Std.bind (route model) (fun _ => .fail error)) := by
  obtain ⟨_, source⟩ := original_first_view
  rw [source, failed]
  simp only [Aeneas.Std.bind_fail]

/-- The checked mount instantiation of apply has only one resolver call. -/
theorem apply_false_only_render (resolve : CallResolver) (app : App) :
    evalCalls resolve [encodeRecord0 app, .boolean false] [] program5 =
      resolve "TodoMvcModel.view.render" [encodeRecord1 app.model, .optionalU32 app.editing] := by
  simp [program5, evalCalls, evalArguments, evalExpr, evalCondition, encodeRecord0,
    Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok]

theorem apply_false_source (resolve : CallResolver) (app : App)
    (render : resolve "TodoMvcModel.view.render" [encodeRecord1 app.model, .optionalU32 app.editing] =
      (do let _ ← view.render app.model app.editing; return Value.unit ())) :
    evalCalls resolve [encodeRecord0 app, .boolean false] [] program5 =
      (do let _ ← apply app false; return Value.unit ()) := by
  rw [apply_false_only_render, render, apply.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok]

#print axioms view_loop_callee
#print axioms snapshot_loop_callee
#print axioms first_view_under_owned_route
#print axioms mount_owned_view_cut
#print axioms install_failure_skips_view
#print axioms apply_false_only_render
#print axioms apply_false_source
end AeneasMountOwnedComposition
