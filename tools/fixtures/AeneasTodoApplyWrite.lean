import AeneasTodoSnapshotCodec

set_option Aeneas.customDoElab false

namespace AeneasTodoApplyWrite
open Aeneas.Std TodoMvcModel

def writeJson : BrowserBoundary.Call := BrowserBoundary.calls[27]

theorem write_json_binding :
    writeJson.name = "dom_write_json" ∧ writeJson.args = [.text, .snapshot] ∧
      writeJson.result = .unit := ⟨rfl, rfl, rfl⟩

def storageKey : String := "todos-rust-llbc"

def rustKey : Str := toStr storageKey (by
  have length : storageKey.toByteArray.size = 15 := by decide +kernel
  rw [length]
  scalar_tac)

theorem exact_key_bytes : (Slice.val rustKey).map (fun byte => byte.val) =
    [116, 111, 100, 111, 115, 45, 114, 117, 115, 116, 45, 108, 108, 98, 99] := by
  exact AeneasTodoMountRead.mount_key_bytes _

theorem source_apply_without_save (app : App) :
    apply app false = view.render app.model app.editing := by
  rw [apply.eq_def]
  simp

theorem source_apply_with_save (app : App) : apply app true = (do
    let saved ← todo.snapshot app.model
    dom_write_json rustKey saved
    view.render app.model app.editing) := by
  rw [apply.eq_def]
  simp [rustKey, storageKey, bind_tc_eq, Aeneas.Std.bind_assoc]

theorem source_snapshot_failure_skips_write_and_render (app : App) (error : Error)
    (failed : todo.snapshot app.model = .fail error) : apply app true = .fail error := by
  rw [source_apply_with_save, failed]
  simp

theorem source_write_failure_skips_render (app : App) (saved : todo.Snapshot) (error : Error)
    (built : todo.snapshot app.model = .ok saved)
    (failed : dom_write_json rustKey saved = .fail error) : apply app true = .fail error := by
  rw [source_apply_with_save, built]
  simp [failed]

theorem source_snapshot_builds_owned_payload (model : todo.Model) (nextId : U32)
    (tasks : alloc.vec.Vec todo.SavedTask)
    (built : todo.snapshot_loop model (alloc.vec.Vec.new todo.SavedTask) 0#u32 =
      .ok (nextId, tasks)) :
    todo.snapshot model = .ok { version := 1#u32, next_id := nextId, tasks } := by
  rw [todo.snapshot.eq_def, built, todo.snapshot_version.eq_def]
  simp [Aeneas.Std.uncurry]

-- Reuse the nominal private codec for the exact successful payload, including
-- its ordered task vector. The checked write still takes a required Snapshot.
theorem private_snapshot_payload (layout : AeneasTodoSnapshotCodec.Layout) (saved : todo.Snapshot) :
    AeneasTodoSnapshotCodec.decode layout (AeneasTodoSnapshotCodec.encode layout (some saved)) =
      some (some saved) := AeneasTodoSnapshotCodec.roundtrip _ _

-- The extraction uses a pure App value, so JS accessor effects are separate
-- premises. This schedule threads caller state and evaluates each read afresh.
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def thenEffect (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β := fun state =>
  match first state with
  | (.error error, observed) => (.error error, observed)
  | (.ok value, observed) => next value observed

def observeThenRender (readModel : Effect σ ε Model) (readEditing : Effect σ ε Editing)
    (render : Model → Editing → Effect σ ε Unit) : Effect σ ε Unit :=
  thenEffect readModel fun model => thenEffect readEditing (render model)

def liveApply (save : Bool) (readModel : Effect σ ε Model) (readEditing : Effect σ ε Editing)
    (snapshot : Model → Effect σ ε Saved) (write : String → Saved → Effect σ ε Unit)
    (render : Model → Editing → Effect σ ε Unit) : Effect σ ε Unit :=
  if save then
    thenEffect readModel fun model =>
    thenEffect (snapshot model) fun saved =>
    thenEffect (write storageKey saved) fun () => observeThenRender readModel readEditing render
  else observeThenRender readModel readEditing render

theorem live_no_save (readModel : Effect σ ε Model) (readEditing : Effect σ ε Editing)
    (snapshot : Model → Effect σ ε Saved) (write : String → Saved → Effect σ ε Unit)
    (render : Model → Editing → Effect σ ε Unit) :
    liveApply false readModel readEditing snapshot write render =
      observeThenRender readModel readEditing render := rfl

theorem live_write_failure_preserves_error_and_state
    (readModel : Effect σ ε Model) (readEditing : Effect σ ε Editing)
    (snapshot : Model → Effect σ ε Saved) (write : String → Saved → Effect σ ε Unit)
    (render : Model → Editing → Effect σ ε Unit) (initial beforeSnapshot beforeWrite failedState : σ)
    (model : Model) (saved : Saved) (error : ε)
    (read : readModel initial = (.ok model, beforeSnapshot))
    (built : snapshot model beforeSnapshot = (.ok saved, beforeWrite))
    (failed : write storageKey saved beforeWrite = (.error error, failedState)) :
    liveApply true readModel readEditing snapshot write render initial = (.error error, failedState) := by
  simp [liveApply, thenEffect, read, built, failed]

theorem live_success_observes_model_and_editing_after_write
    (readModel : Effect σ ε Model) (readEditing : Effect σ ε Editing)
    (snapshot : Model → Effect σ ε Saved) (write : String → Saved → Effect σ ε Unit)
    (render : Model → Editing → Effect σ ε Unit)
    (initial beforeSnapshot beforeWrite afterWrite beforeEditing beforeRender : σ)
    (before after : Model) (saved : Saved) (editing : Editing)
    (read : readModel initial = (.ok before, beforeSnapshot))
    (built : snapshot before beforeSnapshot = (.ok saved, beforeWrite))
    (written : write storageKey saved beforeWrite = (.ok (), afterWrite))
    (lateModel : readModel afterWrite = (.ok after, beforeEditing))
    (lateEditing : readEditing beforeEditing = (.ok editing, beforeRender)) :
    liveApply true readModel readEditing snapshot write render initial = render after editing beforeRender := by
  simp [liveApply, observeThenRender, thenEffect, read, built, written, lateModel, lateEditing]

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let .axiomInfo host ← getConstInfo ``TodoMvcModel.dom_write_json
    | throwError "expected the opaque source storage write"
  let expected ← mkArrow (mkConst ``Str) (← mkArrow (mkConst ``todo.Snapshot)
    (← mkAppM ``Result #[mkConst ``Unit]))
  unless ← isDefEq host.type expected do
    throwError "storage write declaration does not take the exact Str and Snapshot types"
  logInfo "Checked original apply and authorized storage write signature"

#print axioms write_json_binding
#print axioms exact_key_bytes
#print axioms source_apply_without_save
#print axioms source_apply_with_save
#print axioms source_snapshot_failure_skips_write_and_render
#print axioms source_write_failure_skips_render
#print axioms source_snapshot_builds_owned_payload
#print axioms private_snapshot_payload
#print axioms live_no_save
#print axioms live_write_failure_preserves_error_and_state
#print axioms live_success_observes_model_and_editing_after_write

end AeneasTodoApplyWrite
