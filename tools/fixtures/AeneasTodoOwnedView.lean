import TodoDom
import OwnedView
import AeneasBorrowedText

set_option Aeneas.customDoElab false

namespace AeneasTodoOwnedView
open Aeneas.Std

-- Check a supplied view against the existing byte slice constructed from a
-- bounded Lean String. The original Rust lifetime is checked in LLBC.
def checkedView (owned : String) (view : Str) : Option Str :=
  if fits : owned.toByteArray.size ≤ U32.max then
    if view = toStr owned fits then some view else none
  else none

theorem canonical_view_accepted (owned : String) (fits : owned.toByteArray.size ≤ U32.max) :
    checkedView owned (toStr owned fits) = some (toStr owned fits) := by
  simp only [checkedView, dite_eq_left fits, ite_true]

theorem checked_view_exact_bytes (owned : String) (view accepted : Str)
    (checked : checkedView owned view = some accepted) :
    view.val.map (fun byte => byte.val) = owned.toByteArray.toList.map UInt8.toNat := by
  unfold checkedView at checked
  split at checked
  · rename_i fits
    split at checked
    · rename_i exactView
      rw [exactView, AeneasBorrowedText.toStr_values]
    · contradiction
  · contradiction

theorem mismatched_bytes_refuse (owned : String) (view : Str)
    (mismatch : view.val.map (fun byte => byte.val) ≠ owned.toByteArray.toList.map UInt8.toNat) :
    checkedView owned view = none := by
  cases found : checkedView owned view with
  | none => rfl
  | some accepted => exact False.elim (mismatch (checked_view_exact_bytes owned view accepted found))

private abbrev unicode : String := "é\x00🦀"

theorem canonical_unicode_and_nul_bytes :
    (toStr unicode).val.map (fun byte => byte.val) = [195, 169, 0, 240, 159, 166, 128] := by
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

theorem canonical_empty_bytes :
    (toStr "").val.map (fun byte => byte.val) = [] := by
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

theorem dropping_nul_refuses : checkedView unicode (toStr "é🦀") = none := by
  apply mismatched_bytes_refuse
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

private def malformed : Str := Slice.from [255#u8] (by scalar_tac)

theorem invalid_utf8_refuses : checkedView unicode malformed = none := by
  apply mismatched_bytes_refuse
  decide +kernel

theorem overwide_owner_refuses (owned : String) (view : Str) (wide : U32.max < owned.toByteArray.size) :
    checkedView owned view = none := by
  simp only [checkedView, dite_eq_right (Nat.not_le_of_gt wide)]

-- The equality is a premise about the real extracted opaque method. The
-- success path evaluates the original downstream consumer with that view.
theorem probe_refines (owned : String) (before after : U32)
    (fits : owned.toByteArray.size ≤ U32.max)
    (agree : OwnedViewSource.alloc.string.String.as_str owned = .ok (toStr owned fits)) :
    OwnedViewSource.probe owned before after =
      Aeneas.Std.bind (before + 1#u32) (fun initial =>
        Aeneas.Std.bind (OwnedViewSource.observe (toStr owned fits) after) (fun observed => initial + observed)) := by
  rw [OwnedViewSource.probe.eq_def, agree]
  simp only [bind_ok]

theorem prefix_failure_skips_view (owned : String) (after : U32) :
    OwnedViewSource.probe owned 4294967295#u32 after = .fail .integerOverflow := by
  rw [OwnedViewSource.probe.eq_def]
  have overflow : (4294967295#u32 + 1#u32) = Result.fail .integerOverflow := rfl
  simp only [overflow, bind_fail]

theorem view_failure_skips_consumer (owned : String) (after : U32) (error : Error)
    (observed : OwnedViewSource.alloc.string.String.as_str owned = .fail error) :
    OwnedViewSource.probe owned 0#u32 after = .fail error := by
  rw [OwnedViewSource.probe.eq_def]
  have add : (0#u32 + 1#u32) = Result.ok 1#u32 := rfl
  simp only [add, bind_ok, observed, bind_fail]

theorem consumer_failure_skips_final_addition (owned : String) (after : U32) (view : Str) (error : Error)
    (observed : OwnedViewSource.alloc.string.String.as_str owned = .ok view)
    (failed : OwnedViewSource.observe view after = .fail error) :
    OwnedViewSource.probe owned 0#u32 after = .fail error := by
  rw [OwnedViewSource.probe.eq_def]
  have add : (0#u32 + 1#u32) = Result.ok 1#u32 := rfl
  simp only [add, bind_ok, observed, failed, bind_fail]

open TodoMvcModel in
theorem restore_first_title_failure (original accumulated : todo.Model) (nextId previous : U32)
    (rows : alloc.vec.Vec todo.SavedTask) (first : todo.SavedTask) (error : Error)
    (nonempty : 0#usize < alloc.vec.Vec.len rows)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.SavedTask) rows 0#usize = .ok first)
    (failed : TodoMvcModel.alloc.string.String.as_str first.title = .fail error) :
    todo.restore_loop.body original nextId rows accumulated 0#u32 previous = .fail error := by
  rw [todo.restore_loop.body.eq_def]
  have castZero : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp only [castZero, lift, bind_ok, nonempty, ite_true, read, failed, bind_fail]

open TodoMvcModel in
theorem add_view_failure_skips_model_update (app : App) (event : js_dom.Event)
    (field : js_dom.Element) (title : String) (error : Error)
    (prevented : js_dom.Event.prevent_default event = .ok ())
    (required : view.required (toStr ".new-todo") = .ok field)
    (read : js_dom.Element.value field = .ok title)
    (failed : TodoMvcModel.alloc.string.String.as_str title = .fail error) :
    add app event = .fail error := by
  rw [add.eq_def]
  simp only [prevented, required, read, failed, bind_ok, bind_fail]

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    for (source, method) in [
        (`OwnedViewSource.probe, `OwnedViewSource.alloc.string.String.as_str),
        (`TodoMvcModel.todo.restore_loop.body, `TodoMvcModel.alloc.string.String.as_str),
        (`TodoMvcModel.add, `TodoMvcModel.alloc.string.String.as_str)] do
      let .axiomInfo _ ← getConstInfo method | throwError "expected original opaque String view declaration"
      unless (← getUnfoldEqnFor? method (nonRec := true)).isNone do
        throwError "unexpected source definition for String view"
      let some body := (← getConstInfo source).value? | throwError "expected checked caller definition"
      unless (body.find? fun e => e.isAppOfArity method 1).isSome do
        throwError "source does not call the retained String view"
    logInfo "Checked the exact fresh and unchanged callers of opaque String::as_str"

#print axioms canonical_view_accepted
#print axioms checked_view_exact_bytes
#print axioms canonical_unicode_and_nul_bytes
#print axioms canonical_empty_bytes
#print axioms dropping_nul_refuses
#print axioms invalid_utf8_refuses
#print axioms overwide_owner_refuses
#print axioms probe_refines
#print axioms prefix_failure_skips_view
#print axioms view_failure_skips_consumer
#print axioms consumer_failure_skips_final_addition
#print axioms restore_first_title_failure
#print axioms add_view_failure_skips_model_update

end AeneasTodoOwnedView
