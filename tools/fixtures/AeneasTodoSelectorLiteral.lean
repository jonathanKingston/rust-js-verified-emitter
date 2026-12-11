import TodoDom
import AeneasBorrowedText
import Lean

namespace TodoSelectorLiteralEvidence
open Aeneas.Std
open Lean Elab Command Meta

theorem selector_bytes (bound : ".new-todo".toByteArray.size ≤ U32.max) :
    (Slice.val (toStr ".new-todo" bound)).map (fun byte => byte.val) =
      [46, 110, 101, 119, 45, 116, 111, 100, 111] := by
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

-- Instantiate the byte theorem with the actual closed bound in the original
-- extracted add body. The source of that bound need not have a stable name.
run_cmd
  liftTermElabM do
    let some source := (← getConstInfo `TodoMvcModel.add).value?
      | throwError "expected a checked add definition"
    let some selector := source.find? (fun e =>
      e.isAppOfArity ``toStr 2 && e.getAppArgs[0]! == mkStrLit ".new-todo")
      | throwError "expected the retained borrowed selector in TodoMVC add"
    let proof ← mkAppM ``selector_bytes #[selector.getAppArgs[1]!]
    let proofType ← inferType proof
    unless (proofType.find? (· == selector)).isSome do
      throwError "the byte theorem does not use the original selector"
    logInfo "Checked the original TodoMVC add selector bytes"

#print axioms selector_bytes
end TodoSelectorLiteralEvidence
