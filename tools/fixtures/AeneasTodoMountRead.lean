import TodoDom
import AeneasBorrowedText
import BrowserBoundary
import CoreHostCall

set_option Aeneas.customDoElab false

namespace AeneasTodoMountRead
open Aeneas.Std TodoMvcModel

private def readJson : BrowserBoundary.Call := BrowserBoundary.calls[26]

theorem read_json_binding :
    readJson.name = "dom_read_json" ∧ readJson.args = [.text] ∧
      readJson.result = .optionalSnapshot := ⟨rfl, rfl, rfl⟩

private abbrev keyText : String := "todos-rust-llbc"

private def key : Str := toStr "todos-rust-llbc" (by
  have length : "todos-rust-llbc".toByteArray.size = 15 := by decide +kernel
  rw [length]
  scalar_tac)

theorem mount_key_bytes (bound : "todos-rust-llbc".toByteArray.size ≤ U32.max) :
    (Slice.val (toStr "todos-rust-llbc" bound)).map (fun byte => byte.val) =
      [116, 111, 100, 111, 115, 45, 114, 117, 115, 116, 45, 108, 108, 98, 99] := by
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

def arguments : List BrowserBoundary.Wire := [.text keyText]

private theorem valid_arguments : BrowserBoundary.validArgs readJson.args arguments = true := rfl

private def word (value : BrowserBoundary.U32) : U32 := U32.ofNatCore value.val value.isLt

def task (row : BrowserBoundary.SavedTask) : todo.SavedTask :=
  ⟨word row.id, row.completed, row.title⟩

def snapshot (value : BrowserBoundary.Snapshot) (fits : value.tasks.length ≤ U32.max) : todo.Snapshot :=
  ⟨word value.version, word value.nextId, alloc.vec.Vec.from (value.tasks.map task) (by
    rw [List.length_map]
    scalar_tac)⟩

theorem task_fields (row : BrowserBoundary.SavedTask) :
    (task row).id.val = row.id.val ∧ (task row).completed = row.completed ∧
    (task row).title.toByteArray = row.title.toByteArray := ⟨rfl, rfl, rfl⟩

theorem snapshot_fields_and_order (value : BrowserBoundary.Snapshot) (fits : value.tasks.length ≤ U32.max) :
    (snapshot value fits).version.val = value.version.val ∧
    (snapshot value fits).next_id.val = value.nextId.val ∧
    (snapshot value fits).tasks.val = value.tasks.map task := by
  exact ⟨rfl, rfl, alloc.vec.Vec.from_val _ _⟩

-- The input is an observation of the authorized wrapper, after its storage
-- try/catch and result guard. The model does not re-read the payload object.
def checkedOutcome (wire : Except ε BrowserBoundary.Wire) :
    Option (Except ε (Option todo.Snapshot)) :=
  match wire with
  | .error error => some (.error error)
  | .ok value =>
    match BrowserBoundary.checkResult readJson arguments value with
    | none => none
    | some none => some (.ok none)
    | some (some saved) =>
      if fits : saved.tasks.length ≤ U32.max then some (.ok (some (snapshot saved fits)))
      else none

theorem null_is_none : checkedOutcome (ε := Unit) (.ok .null) = some (.ok none) := rfl

theorem invalid_payload_is_none (fields : List (String × BrowserBoundary.Wire))
    (invalid : (fields.lookup "value" >>= BrowserBoundary.decodeSnapshot) = none) :
    checkedOutcome (ε := Unit) (.ok (.object fields)) = some (.ok none) := by
  have decoded : BrowserBoundary.checkResult readJson arguments (.object fields) = some none := by
    unfold BrowserBoundary.checkResult
    rw [ite_eq_left valid_arguments]
    exact BrowserBoundary.malformed_snapshot_recovers fields invalid
  simp only [checkedOutcome, decoded]

theorem checked_snapshot_keeps_payload (wire : BrowserBoundary.Wire) (value : BrowserBoundary.Snapshot)
    (checked : BrowserBoundary.checkResult readJson arguments wire = some (some value))
    (fits : value.tasks.length ≤ U32.max) :
    checkedOutcome (ε := Unit) (.ok wire) = some (.ok (some (snapshot value fits))) := by
  simp [checkedOutcome, checked, fits]

theorem overwide_snapshot_refuses (wire : BrowserBoundary.Wire) (value : BrowserBoundary.Snapshot)
    (checked : BrowserBoundary.checkResult readJson arguments wire = some (some value))
    (wide : U32.max < value.tasks.length) :
    checkedOutcome (ε := Unit) (.ok wire) = none := by
  simp [checkedOutcome, checked, Nat.not_le_of_gt wide]

def checkedStep (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ) (initial : σ) :
    Option (Except ε (Option todo.Snapshot) × σ) :=
  let (wire, after) := host (before initial) arguments
  (checkedOutcome wire).map fun outcome => CoreHostCall.step id (fun _ => (outcome, after))
    (fun saved state => (saved, state)) after

def sourceResult (classify : ε → Error) : Except ε (Option todo.Snapshot) → Result (Option todo.Snapshot)
  | .ok saved => .ok saved
  | .error error => .fail (classify error)

noncomputable def initialModel (saved : Option todo.Snapshot) : Result todo.Model :=
  match saved with
  | none => todo.new_model
  | some saved => todo.restore saved

-- Use the continuation from the checked source equation itself.
theorem mount_prefix :
    ∃ resume : todo.Model → Result App,
      mount = Aeneas.Std.bind (Aeneas.Std.bind (dom_read_json key) initialModel) resume := by
  refine ⟨?resume, ?same⟩
  case same =>
    rw [mount.eq_def, Aeneas.Std.bind_assoc]
    rfl

theorem mount_read_refines (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (classify : ε → Error) (initial after : σ) (wire : Except ε BrowserBoundary.Wire)
    (outcome : Except ε (Option todo.Snapshot))
    (observed : host (before initial) arguments = (wire, after))
    (checked : checkedOutcome wire = some outcome)
    (agrees : dom_read_json key = sourceResult classify outcome) :
    checkedStep before host initial = some (outcome, after) ∧
    ∃ resume : todo.Model → Result App,
      mount = Aeneas.Std.bind (Aeneas.Std.bind (sourceResult classify outcome) initialModel) resume := by
  constructor
  · cases outcome <;> simp [checkedStep, observed, checked, CoreHostCall.step]
  · obtain ⟨resume, actual⟩ := mount_prefix
    exact ⟨resume, by rw [actual, agrees]⟩

theorem outward_exception_keeps_identity_and_state (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (initial after : σ) (original : ε)
    (observed : host (before initial) arguments = (.error original, after)) :
    checkedStep before host initial = some (.error original, after) := by
  simp [checkedStep, observed, checkedOutcome, CoreHostCall.step]

theorem mount_read_failure_skips_restore_and_route (error : Error)
    (agrees : dom_read_json key = .fail error) : mount = .fail error := by
  obtain ⟨resume, actual⟩ := mount_prefix
  rw [actual, agrees, bind_fail, bind_fail]

theorem mount_restore_failure_skips_route (saved : todo.Snapshot) (error : Error)
    (agrees : dom_read_json key = .ok (some saved))
    (failed : todo.restore saved = .fail error) : mount = .fail error := by
  obtain ⟨resume, actual⟩ := mount_prefix
  rw [actual, agrees, bind_ok]
  change Aeneas.Std.bind (todo.restore saved) resume = .fail error
  rw [failed, bind_fail]

theorem restore_version_guard (saved : todo.Snapshot) (wrong : saved.version ≠ 1#u32) :
    todo.restore saved = todo.new_model := by
  rw [todo.restore.eq_def, todo.snapshot_version.eq_def]
  have bits : saved.version.val ≠ 1 := by
    intro same
    apply wrong
    apply UScalar.eq_of_val_eq
    simpa using same
  simp [bind_ok, bits]

theorem restore_next_id_guard (saved : todo.Snapshot) (zero : saved.next_id = 0#u32) :
    todo.restore saved = todo.new_model := by
  rw [todo.restore.eq_def, todo.snapshot_version.eq_def]
  simp [bind_ok, zero]

theorem restore_empty_collection (fallback accumulated : todo.Model) (nextId : U32) :
    todo.restore_loop.body fallback nextId (alloc.vec.Vec.new todo.SavedTask) accumulated 0#u32 0#u32 =
      .ok (.done { accumulated with next_id := nextId }) := by
  rw [todo.restore_loop.body.eq_def]
  simp [lift, bind_ok]

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    let .axiomInfo _ ← getConstInfo `TodoMvcModel.dom_read_json
      | throwError "expected the original opaque dom_read_json"
    unless (← getUnfoldEqnFor? `TodoMvcModel.dom_read_json (nonRec := true)).isNone do
      throwError "unexpected source equation for dom_read_json"
    let some body := (← getConstInfo `TodoMvcModel.mount).value?
      | throwError "expected retained mount body"
    let some call := body.find? (fun term => term.isAppOfArity ``TodoMvcModel.dom_read_json 1)
      | throwError "expected actual dom_read_json call in mount"
    let literal := call.getAppArgs[0]!
    unless literal.isAppOfArity ``toStr 2 && literal.getAppArgs[0]! == mkStrLit "todos-rust-llbc" do
      throwError "expected the exact mount storage key"
    let proof ← mkAppM ``mount_key_bytes #[literal.getAppArgs[1]!]
    unless ((← inferType proof).find? (· == literal)).isSome do
      throwError "expected key byte proof for the actual mount argument"
    logInfo "Checked the original mount storage read and exact key bytes"

#print axioms read_json_binding
#print axioms mount_key_bytes
#print axioms task_fields
#print axioms snapshot_fields_and_order
#print axioms null_is_none
#print axioms invalid_payload_is_none
#print axioms checked_snapshot_keeps_payload
#print axioms overwide_snapshot_refuses
#print axioms mount_prefix
#print axioms mount_read_refines
#print axioms outward_exception_keeps_identity_and_state
#print axioms mount_read_failure_skips_restore_and_route
#print axioms mount_restore_failure_skips_route
#print axioms restore_version_guard
#print axioms restore_next_id_guard
#print axioms restore_empty_collection

end AeneasTodoMountRead
