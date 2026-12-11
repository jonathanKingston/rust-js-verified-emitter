import CoreVectorAppend
import AeneasMountRenderContinuation

set_option Aeneas.customDoElab false

namespace AeneasMountLiveStorage
open Aeneas.Std TodoMvcModel AeneasMountOwnedReplay AeneasMountOwnedComposition
  AeneasMountRenderContinuation AeneasScalar

/-- Ownership of restorable tasks comes from the local Core operations. A live
    length observation is never evidence for either constructor. -/
inductive BuiltTasks : List todo.Task → Prop where
  | empty : BuiltTasks []
  | append {before after : List todo.Task} (row : todo.Task) :
      BuiltTasks before → CoreVectorAppend.append U32.max before row = some after →
      BuiltTasks after

theorem built_tasks_bounded {rows : List todo.Task} (built : BuiltTasks rows) :
    rows.length ≤ U32.max := by
  cases built with
  | empty => exact Nat.zero_le _
  | @append before after row _ step =>
    by_cases fits : before.length < U32.max
    · rw [CoreVectorAppend.success_keeps_prefix_and_appends _ _ _ fits] at step
      cases step
      simpa using Nat.succ_le_of_lt fits
    · rw [CoreVectorAppend.rejects_full_without_a_result _ _ _ (Nat.le_of_not_gt fits)] at step
      contradiction

/-- State retains observations even on failure. The successful reader returns
    the checked wire identity, with the original schema; it can leave
    externally visible state which every subsequent projection must use. -/
abbrev Effect (State Error α : Type) := State → State × Except Error α

def andThen (effect : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β :=
  fun state =>
    match effect state with
    | (observed, .ok value) => next value observed
    | (observed, .error cause) => (observed, .error cause)

/-- Interface to the authenticated target graph. The Some case runs the
    original relocated Core restore on the original handle. Its runtime
    projection/failure semantics are supplied by Core and Oxc. This interface
    exposes only the successful owned result of that execution. -/
structure Operations (State Error Wire : Type) where
  read : Str → Effect State Error (Option Wire)
  restore : Wire → Effect State Error todo.Model
  newModel : Effect State Error todo.Model
  restoreBuilt : ∀ wire state observed model,
    restore wire state = (observed, .ok model) → BuiltTasks model.tasks.val
  newModelBuilt : ∀ state observed model,
    newModel state = (observed, .ok model) → BuiltTasks model.tasks.val

def runStorage (operations : Operations σ ε wire) : Effect σ ε todo.Model :=
  andThen (operations.read (toStr "todos-rust-llbc")) fun
    | some captured => operations.restore captured
    | none => operations.newModel

theorem present_uses_observed_wire_state (operations : Operations σ ε wire)
    (state observed : σ) (captured : wire)
    (read : operations.read (toStr "todos-rust-llbc") state = (observed, .ok (some captured))) :
    runStorage operations state = operations.restore captured observed := by
  simp [runStorage, andThen, read]

theorem absent_runs_only_constructor (operations : Operations σ ε wire) (state observed : σ)
    (read : operations.read (toStr "todos-rust-llbc") state = (observed, .ok none)) :
    runStorage operations state = operations.newModel observed := by
  simp [runStorage, andThen, read]

theorem prefix_tasks_built (operations : Operations σ ε wire) {state observed : σ}
    {model : todo.Model} (success : runStorage operations state = (observed, .ok model)) :
    BuiltTasks model.tasks.val := by
  rcases read : operations.read (toStr "todos-rust-llbc") state with ⟨afterRead, result⟩
  cases result with
  | error => simp [runStorage, andThen, read] at success
  | ok saved =>
    cases saved with
    | none =>
      rw [absent_runs_only_constructor operations state afterRead read] at success
      exact operations.newModelBuilt afterRead observed model success
    | some captured =>
      rw [present_uses_observed_wire_state operations state afterRead captured read] at success
      exact operations.restoreBuilt captured afterRead observed model success

def ownedPrefix (operations : Operations σ ε wire) : Effect σ ε OwnedModel :=
  fun state =>
    match h : runStorage operations state with
    | (observed, .ok model) => (observed, .ok ⟨model, built_tasks_bounded (prefix_tasks_built operations h)⟩)
    | (observed, .error cause) => (observed, .error cause)

theorem ownership_erases_to_actual_output (operations : Operations σ ε wire) (state : σ) :
    ((ownedPrefix operations state).1, (ownedPrefix operations state).2.map Subtype.val) =
      runStorage operations state := by
  unfold ownedPrefix
  split <;> rename_i _ _ observed <;> exact observed.symm

theorem prefix_failure_skips_continuation (operations : Operations σ ε wire)
    (state observed : σ) (cause : ε)
    (failed : runStorage operations state = (observed, .error cause))
    (next : OwnedModel → Effect σ ε α) :
    andThen (ownedPrefix operations) next state = (observed, .error cause) := by
  have failedOwned : ownedPrefix operations state = (observed, .error cause) := by
    unfold ownedPrefix
    split
    · rename_i _ _ observed
      rw [failed] at observed
      cases observed
    · rename_i _ _ observed
      rw [failed] at observed
      cases observed
      rfl
  simp [andThen, failedOwned]

theorem completed_storage_feeds_exact_renderer (operations : Operations σ ε wire)
    (width : System.Platform.numBits = 64) (state observed : σ) (model : todo.Model)
    (success : runStorage operations state = (observed, .ok model)) (filter : todo.Filter) :
    let bounded : OwnedModel := ⟨model, built_tasks_bounded (prefix_tasks_built operations success)⟩
    ownedPrefix operations state = (observed, .ok bounded) ∧
      firstOwnedRender bounded filter =
        (do return Value.unit (← view.render (routedModel bounded filter) none)) := by
  refine ⟨?_, first_owned_render_source width _ _⟩
  unfold ownedPrefix
  split
  · rename_i _ _ observed
    rw [success] at observed
    cases observed
    rfl
  · rename_i _ _ observed
    rw [success] at observed
    cases observed

/-- This is the remaining contextual source claim. The ownership theorem
    does not identify the live observations with an immutable Snapshot. -/
def reflect (error : ε → Aeneas.Std.Error) : Except ε α → Result α
  | .ok value => .ok value
  | .error cause => .fail (error cause)

/-- A particular read can use the functional source cut when its host outcome
    and the selected target continuation both have source interpretations.
    The Some premise applies to that handle after the read's effects. -/
theorem storage_outcome_from_operations (operations : Operations σ ε wire)
    (state : σ) (error : ε → Aeneas.Std.Error) (snapshot : wire → todo.Snapshot)
    (reader : dom_read_json (toStr "todos-rust-llbc") =
      reflect error ((operations.read (toStr "todos-rust-llbc") state).2.map (Option.map snapshot)))
    (empty : ∀ observed,
      operations.read (toStr "todos-rust-llbc") state = (observed, .ok none) →
      reflect error (operations.newModel observed).2 = todo.new_model)
    (present : ∀ observed captured,
      operations.read (toStr "todos-rust-llbc") state = (observed, .ok (some captured)) →
      reflect error (operations.restore captured observed).2 = todo.restore (snapshot captured)) :
    reflect error (runStorage operations state).2 = readModel := by
  unfold readModel
  rw [reader]
  rcases read : operations.read (toStr "todos-rust-llbc") state with ⟨observed, result⟩
  cases result with
  | error => simp [runStorage, andThen, read, reflect, Except.map, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_fail]
  | ok saved =>
    cases saved with
    | none =>
      rw [absent_runs_only_constructor operations state observed read]
      simpa [reflect, Except.map, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using empty observed read
    | some captured =>
      rw [present_uses_observed_wire_state operations state observed captured read]
      simpa [reflect, Except.map, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] using present observed captured read

private abbrev frozenEmpty : todo.Snapshot :=
  ⟨1#u32, 9#u32, alloc.vec.Vec.new todo.SavedTask⟩

theorem frozen_empty_restores_empty :
    todo.restore frozenEmpty =
      .ok ⟨alloc.vec.Vec.new todo.Task, 9#u32, todo.Filter.All⟩ := by
  have nextNonzero : 9#u32 ≠ 0#u32 := by decide +kernel
  simp only [todo.restore.eq_def, todo.snapshot_version.eq_def, Aeneas.Std.bind_ok,
    ↓reduceIte, nextNonzero, frozenEmpty, todo.new_model.eq_def]
  rw [todo.restore_loop.eq_def, loop.eq_def]
  simp [todo.restore_loop.body.eq_def, lift, Aeneas.Std.bind_ok]

theorem first_observation_does_not_determine_restored_tasks
    (model : todo.Model) (hasRows : model.tasks.val ≠ [])
    (read : dom_read_json (toStr "todos-rust-llbc") = .ok (some frozenEmpty)) :
    Result.ok model ≠ readModel := by
  intro same
  rw [readModel, read, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] at same
  change Result.ok model = todo.restore frozenEmpty at same
  rw [frozen_empty_restores_empty] at same
  exact hasRows (congrArg (fun model : todo.Model => model.tasks.val) (Result.ok_injective same))

theorem mount_from_live_storage_refinement (operations : Operations σ ε wire)
    (width : System.Platform.numBits = 64) (state : σ) (error : ε → Aeneas.Std.Error)
    (storageRefinement : reflect error (runStorage operations state).2 = readModel) :
    ∃ finish : todo.Model → Result App,
      mount = Aeneas.Std.bind (reflect error (ownedPrefix operations state).2) (fun owned =>
        Aeneas.Std.bind routeFilter (fun filter =>
          let routed := routedModel owned filter
          Aeneas.Std.bind view.install (fun _ =>
            Aeneas.Std.bind (view.render routed none) (fun _ => finish routed)))) := by
  have output : Aeneas.Std.bind (reflect error (ownedPrefix operations state).2)
      (fun owned => .ok owned.val) = readModel := by
    rw [← storageRefinement, ← ownership_erases_to_actual_output operations state]
    cases (ownedPrefix operations state).2 <;>
      simp only [reflect, Except.map, Aeneas.Std.bind_fail, Aeneas.Std.bind_ok]
  obtain ⟨finish, source, _⟩ := mount_owned_render_cut width _ output
  exact ⟨finish, source⟩

#print axioms built_tasks_bounded
#print axioms present_uses_observed_wire_state
#print axioms absent_runs_only_constructor
#print axioms ownership_erases_to_actual_output
#print axioms prefix_failure_skips_continuation
#print axioms completed_storage_feeds_exact_renderer
#print axioms storage_outcome_from_operations
#print axioms frozen_empty_restores_empty
#print axioms first_observation_does_not_determine_restored_tasks
#print axioms mount_from_live_storage_refinement

end AeneasMountLiveStorage
