import TodoDom
import AeneasPrivateDecoders
import AeneasTodoMountRead

namespace AeneasTodoSnapshotCodec
open Aeneas.Std AeneasScalar AeneasPrivateDecoders TodoMvcModel

/-- IDs assigned to the two retained nominal declarations in a private unit. -/
structure Layout where
  snapshot : Nat
  savedTask : Nat

private def encodeRow (id : Nat) (row : todo.SavedTask) : Value :=
  .record id [.uint row.id, .boolean row.completed, .string row.title]

private def decodeRow (id : Nat) : Value → Option todo.SavedTask
  | .record tag [.uint ident, .boolean completed, .string title] =>
    if tag = id then some ⟨ident, completed, title⟩ else none
  | _ => none

private def encodeSnapshot (layout : Layout) (value : todo.Snapshot) : Value :=
  .record layout.snapshot [.uint value.version, .uint value.next_id,
    encodeVector (.record layout.savedTask) (encodeRow layout.savedTask) value.tasks]

private def decodeSnapshot (layout : Layout) : Value → Option todo.Snapshot
  | .record tag [.uint version, .uint nextId, rows] => do
    if tag != layout.snapshot then none else
      let tasks ← decodeVector (.record layout.savedTask) (decodeRow layout.savedTask) rows
      some ⟨version, nextId, tasks⟩
  | _ => none

def encode (layout : Layout) : Option todo.Snapshot → Value :=
  encodeOptionalRecord layout.snapshot (encodeSnapshot layout)

/-- An absent snapshot is a successful decode. Malformed private values fail. -/
def decode (layout : Layout) : Value → Option (Option todo.Snapshot)
  | .optionalRecord tag payload =>
    if tag = layout.snapshot then payload.mapM (decodeSnapshot layout) else none
  | _ => none

private theorem row_roundtrip (id : Nat) (row : todo.SavedTask) :
    decodeRow id (encodeRow id row) = some row := by
  cases row
  simp [decodeRow, encodeRow]

private theorem row_sound (id : Nat) (value : Value) (row : todo.SavedTask)
    (decoded : decodeRow id value = some row) : encodeRow id row = value := by
  fun_cases decodeRow id value <;> simp_all [decodeRow, encodeRow]
  cases decoded
  simp

private theorem snapshot_roundtrip (layout : Layout) (snapshot : todo.Snapshot) :
    decodeSnapshot layout (encodeSnapshot layout snapshot) = some snapshot := by
  cases snapshot
  simp [decodeSnapshot, encodeSnapshot, decodeVector_roundtrip, row_roundtrip]

private theorem snapshot_sound (layout : Layout) (value : Value) (snapshot : todo.Snapshot)
    (decoded : decodeSnapshot layout value = some snapshot) : encodeSnapshot layout snapshot = value := by
  fun_cases decodeSnapshot layout value <;> simp_all [decodeSnapshot, encodeSnapshot]
  rename_i _tag _version _nextId rows _sameTag
  cases parsed : decodeVector (.record layout.savedTask) (decodeRow layout.savedTask) rows with
  | none => simp [parsed] at decoded
  | some tasks =>
    simp [parsed] at decoded
    cases decoded
    exact ⟨rfl, rfl, decodeVector_sound _ _ _ (row_sound layout.savedTask) _ _ parsed⟩

theorem roundtrip (layout : Layout) (snapshot : Option todo.Snapshot) :
    decode layout (encode layout snapshot) = some snapshot := by
  cases snapshot <;> simp [decode, encode, encodeOptionalRecord, snapshot_roundtrip]

theorem sound (layout : Layout) (value : Value) (snapshot : Option todo.Snapshot)
    (decoded : decode layout value = some snapshot) : encode layout snapshot = value := by
  cases value <;> try contradiction
  case optionalRecord tag payload =>
    by_cases exactTag : tag = layout.snapshot
    · subst tag
      cases payload with
      | none => simp [decode] at decoded; subst snapshot; rfl
      | some raw =>
        cases parsed : decodeSnapshot layout raw with
        | none => simp [decode, parsed] at decoded
        | some item =>
          simp [decode, parsed] at decoded
          subst snapshot
          simp [encode, encodeOptionalRecord, snapshot_sound layout raw item parsed]
    · simp [decode, exactTag] at decoded

/-- Adapt the established BrowserBoundary observation to a private value.
    This step starts after the authorized host call has been observed. -/
def checkedValue (layout : Layout) (wire : Except ε BrowserBoundary.Wire) :
    Option (Except ε Value) :=
  (AeneasTodoMountRead.checkedOutcome wire).map (fun result => result.map (encode layout))

def decodeOutcome (layout : Layout) : Except ε Value → Option (Except ε (Option todo.Snapshot))
  | .error error => some (.error error)
  | .ok value => (decode layout value).map Except.ok

theorem checked_host_roundtrip (layout : Layout) (wire : Except ε BrowserBoundary.Wire) :
    (checkedValue layout wire).bind (decodeOutcome layout) =
      AeneasTodoMountRead.checkedOutcome wire := by
  unfold checkedValue
  cases AeneasTodoMountRead.checkedOutcome wire with
  | none => rfl
  | some result =>
    cases result with
    | error => rfl
    | ok saved => simp [decodeOutcome, Except.map, roundtrip]

private def snapshotFields (layout : Layout) : List OptionalField :=
  [.u32, .u32, .vector (.record layout.savedTask) (.record layout.savedTask [.u32, .bool, .string])]

theorem encoded_snapshot_matches_nested_fields (layout : Layout) (snapshot : todo.Snapshot) :
    optionalRecordPayloadMatches layout.snapshot (snapshotFields layout)
      (encodeSnapshot layout snapshot) = true := by
  simp [snapshotFields, encodeSnapshot, optionalRecordPayloadMatches, optionalRecordFieldMatches,
    optionalRecordFieldsMatch, optionalVectorElement, encodeVector, encodeRow]

theorem checked_host_some_matches_nested_fields (layout : Layout) (wire : Except ε BrowserBoundary.Wire)
    (snapshot : todo.Snapshot) (checked : AeneasTodoMountRead.checkedOutcome wire = some (.ok (some snapshot))) :
    ∃ payload, checkedValue layout wire = some (.ok (.optionalRecord layout.snapshot (some payload))) ∧
      optionalRecordPayloadMatches layout.snapshot (snapshotFields layout) payload = true := by
  refine ⟨encodeSnapshot layout snapshot, ?_, encoded_snapshot_matches_nested_fields layout snapshot⟩
  simp [checkedValue, checked, Except.map, encode, encodeOptionalRecord]

private abbrev testLayout : Layout := ⟨3, 4⟩

private def valueWith (tag : Nat) (rows : List Value) : Value :=
  .optionalRecord 3 (some (.record 3 [.uint 1#u32, .uint 4294967295#u32, .vector (.record tag) rows]))

private def present : todo.Snapshot :=
  ⟨1#u32, 4294967295#u32, alloc.vec.Vec.from
    [⟨0#u32, false, ""⟩, ⟨4294967295#u32, true, "é\x00🦀"⟩] (by scalar_tac)⟩

example : decode testLayout (encode testLayout none) = some none := roundtrip _ _
example : decode testLayout (valueWith 4
    [.record 4 [.uint 0#u32, .boolean false, .string ""],
     .record 4 [.uint 4294967295#u32, .boolean true, .string "é\x00🦀"]]) =
    some (some present) := by
  change decode testLayout (encode testLayout (some present)) = _
  exact roundtrip _ _

example : decode testLayout (.optionalRecord 4 none) = none := rfl
example : decode testLayout (.optionalRecord 3 (some (.record 4 []))) = none := rfl
example : decode testLayout (valueWith 3 []) = none := rfl
example : decode testLayout (valueWith 4 [.record 3 [.uint 0#u32, .boolean false, .string ""]]) = none := rfl
example : decode testLayout (valueWith 4 [.record 4 [.byte 0#u8, .boolean false, .string ""]]) = none := rfl
example : decode testLayout (valueWith 4 [.record 4 [.uint 0#u32, .boolean false]]) = none := rfl

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let .axiomInfo host ← getConstInfo ``TodoMvcModel.dom_read_json
    | throwError "expected the opaque source storage read"
  let expected ← mkArrow (mkConst ``Str) (← mkAppM ``Result #[← mkAppM ``Option #[mkConst ``todo.Snapshot]])
  unless ← isDefEq host.type expected do
    throwError "mount storage declaration does not return the checked snapshot type"
  let .defnInfo source ← getConstInfo ``TodoMvcModel.mount
    | throwError "missing checked mount body"
  unless (source.value.find? (·.isAppOfArity ``TodoMvcModel.dom_read_json 1)).isSome do
    throwError "mount has no call to the checked snapshot declaration"
  logInfo "Checked the snapshot codec against the retained mount storage result type"

#print axioms roundtrip
#print axioms sound
#print axioms checked_host_roundtrip
#print axioms encoded_snapshot_matches_nested_fields
#print axioms checked_host_some_matches_nested_fields

end AeneasTodoSnapshotCodec
