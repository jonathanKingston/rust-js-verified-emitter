import TodoDom
import AeneasBorrowedText
import BrowserBoundary
import CoreHostCall

set_option Aeneas.customDoElab false

namespace AeneasTodoClosestHost
open Aeneas.Std TodoMvcModel

private def closest : BrowserBoundary.Call := BrowserBoundary.calls[2]

theorem closest_binding :
    closest.name = "dom_closest" ∧ closest.args = [.u32, .text] ∧ closest.result = .u32 :=
  ⟨rfl, rfl, rfl⟩

def arguments (event : js_dom.Event) (selector : String) : List BrowserBoundary.Wire :=
  [.nat event.raw.val, .text selector]

theorem arguments_valid (event : js_dom.Event) (selector : String) :
    BrowserBoundary.validArgs closest.args (arguments event selector) = true := by
  rw [closest_binding.2.1]
  have bounded : event.raw.val < 4294967296 := by scalar_tac
  simp [arguments, BrowserBoundary.validArgs, BrowserBoundary.decode, BrowserBoundary.decodeU32,
    BrowserBoundary.decodeText, bounded, Option.isSome]

-- A normal return has to satisfy the checked wire schema. On an exception the
-- model keeps the original error value, which can carry host object identity.
def checkedOutcome (args : List BrowserBoundary.Wire) (wire : Except ε BrowserBoundary.Wire) :
    Option (Except ε BrowserBoundary.U32) :=
  match wire with
  | .ok value => (BrowserBoundary.checkResult closest args value).map Except.ok
  | .error error => if BrowserBoundary.validArgs closest.args args then some (.error error) else none

def wrap (raw : BrowserBoundary.U32) : Option BrowserBoundary.U32 :=
  if raw.val = 0 then none else some raw

def checkedStep (before : σ → σ) (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (initial : σ) (event : js_dom.Event) (view : Str) : Option (Except ε (Option BrowserBoundary.U32) × σ) :=
  match AeneasBorrowedText.decode view with
  | none => none
  | some selector =>
    let args := arguments event selector
    let (wire, after) := host (before initial) args
    (checkedOutcome args wire).map fun outcome =>
      CoreHostCall.step id (fun _ => (outcome, after)) (fun raw state => (wrap raw, state)) after

private def word (raw : BrowserBoundary.U32) : U32 := U32.ofNatCore raw.val raw.isLt

def sourceHost (classify : ε → Error) : Except ε BrowserBoundary.U32 → Result U32
  | .ok raw => .ok (word raw)
  | .error error => .fail (classify error)

def sourceResult (classify : ε → Error) :
    Except ε (Option BrowserBoundary.U32) → Result (Option js_dom.Element)
  | .ok value => .ok (value.map fun raw => ⟨word raw⟩)
  | .error error => .fail (classify error)

private theorem optional_element_wrap (raw : BrowserBoundary.U32) :
    js_dom.optional_element (word raw) = .ok ((wrap raw).map fun value => (⟨word value⟩ : js_dom.Element)) := by
  have zero : word raw = 0#u32 ↔ raw.val = 0 := by
    constructor
    · intro equal
      simpa [word] using congrArg (fun value : U32 => value.val) equal
    · intro equal
      apply UScalar.eq_of_val_eq
      simpa [word] using equal
  rw [js_dom.optional_element.eq_def]
  by_cases absent : raw.val = 0 <;> simp [wrap, absent, zero]

-- `agrees` is the only authority about the opaque Aeneas host declaration.
-- The checked host observation includes its ordered state transition. The
-- projection into Aeneas classifies an exception only at that final boundary.
theorem closest_refines (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (classify : ε → Error) (initial after : σ) (event : js_dom.Event) (view : Str)
    (selector : String) (wire : Except ε BrowserBoundary.Wire) (outcome : Except ε BrowserBoundary.U32)
    (decoded : AeneasBorrowedText.decode view = some selector)
    (observed : host (before initial) (arguments event selector) = (wire, after))
    (checked : checkedOutcome (arguments event selector) wire = some outcome)
    (agrees : js_dom.dom_closest event.raw view = sourceHost classify outcome) :
    checkedStep before host initial event view = some (outcome.map wrap, after) ∧
    js_dom.Event.closest event view = sourceResult classify (outcome.map wrap) := by
  constructor
  · cases outcome <;> simp [checkedStep, decoded, observed, checked, CoreHostCall.step, Except.map]
  · rw [js_dom.Event.closest.eq_def, agrees]
    cases outcome with
    | ok raw => simpa [sourceHost, sourceResult, Except.map, bind_tc_eq, bind_ok] using optional_element_wrap raw
    | error error => simp [sourceHost, sourceResult, Except.map, bind_fail]

theorem invalid_utf8_refuses (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (initial : σ) (event : js_dom.Event) (view : Str)
    (bad : ¬ (AeneasBorrowedText.bytes view).IsValidUTF8) :
    checkedStep before host initial event view = none := by
  simp [checkedStep, AeneasBorrowedText.decode_refuses_invalid bad]

theorem malformed_result_refuses (event : js_dom.Event) (selector : String) :
    checkedOutcome (ε := Unit) (arguments event selector) (.ok (.nat (2 ^ 32))) = none := by
  change (BrowserBoundary.checkResult closest (arguments event selector) (.nat (2 ^ 32))).map _ = none
  unfold BrowserBoundary.checkResult
  rw [ite_eq_left (arguments_valid event selector)]
  change (BrowserBoundary.decodeU32 (.nat (2 ^ 32))).map _ = none
  rfl

theorem zero_is_absence : wrap ⟨0, by decide⟩ = none := rfl

theorem nonzero_preserves_handle (raw : BrowserBoundary.U32) (nonzero : raw.val ≠ 0) :
    wrap raw = some raw := ite_eq_right nonzero

theorem max_handle_keeps_identity :
    let maximum : BrowserBoundary.U32 := ⟨4294967295, by decide⟩
    wrap maximum = some maximum := rfl

theorem error_preserves_state_and_identity (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (initial after : σ) (event : js_dom.Event) (view : Str) (selector : String) (original : ε)
    (decoded : AeneasBorrowedText.decode view = some selector)
    (observed : host (before initial) (arguments event selector) = (.error original, after)) :
    checkedStep before host initial event view = some (.error original, after) := by
  simp [checkedStep, checkedOutcome, decoded, observed, arguments_valid, CoreHostCall.step]

-- These statements unfold the real loop body and leave both foreign effects
-- as premises. They express the source order only.
theorem unmount_remove_failure_skips_unlisten (app : App) (error : Error)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (removed : alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize = .fail error) :
    unmount_loop.body app = .fail error := by
  rw [unmount_loop.body.eq_def]
  simp [nonempty, removed, bind_fail]

theorem unmount_unlisten_failure_skips_continuation (app : App) (listener : js_dom.Listener)
    (rest : alloc.vec.Vec js_dom.Listener) (error : Error)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (removed : alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize = .ok (listener, rest))
    (detached : js_dom.Listener.remove listener = .fail error) :
    unmount_loop.body app = .fail error := by
  rw [unmount_loop.body.eq_def]
  simp [nonempty, removed, detached, bind_ok, bind_fail]

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    let declarations : List Name := [`TodoMvcModel.js_dom.dom_closest, `TodoMvcModel.dom_read_json,
      `TodoMvcModel.alloc.string.String.as_str, `TodoMvcModel.alloc.vec.Vec.remove]
    for declaration in declarations do
      let .axiomInfo _ ← getConstInfo declaration | throwError "expected retained opaque declaration: {declaration}"
      unless (← getUnfoldEqnFor? declaration (nonRec := true)).isNone do
        throwError "unexpected source equation for retained declaration: {declaration}"
    let event ← getConstInfo `TodoMvcModel.js_dom.Event.closest
    unless (event.value?.bind fun body => body.find? fun e =>
        e.getAppFn.isConstOf `TodoMvcModel.js_dom.dom_closest).isSome do
      throwError "expected original closest declaration in retained Event::closest"
    logInfo "Checked exact Event::closest host declaration and four opaque boundaries"

#print axioms closest_binding
#print axioms arguments_valid
#print axioms closest_refines
#print axioms invalid_utf8_refuses
#print axioms malformed_result_refuses
#print axioms zero_is_absence
#print axioms nonzero_preserves_handle
#print axioms max_handle_keeps_identity
#print axioms error_preserves_state_and_identity
#print axioms unmount_remove_failure_skips_unlisten
#print axioms unmount_unlisten_failure_skips_continuation

end AeneasTodoClosestHost
