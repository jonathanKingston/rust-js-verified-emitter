import AeneasTodoClosestHost
import AeneasTodoBeginEdit

set_option Aeneas.customDoElab false

namespace AeneasTodoClosestCaller
open Aeneas.Std TodoMvcModel AeneasTodoClosestHost

def label : Str := toStr ".todo-list label"

theorem label_bytes :
    (Slice.val label).map (fun byte => byte.val) =
      [46, 116, 111, 100, 111, 45, 108, 105, 115, 116, 32, 108, 97, 98, 101, 108] := by
  unfold label
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

def matchOutcome (classify : ε → Error) : Except ε Bool → Result Bool
  | .ok found => .ok found
  | .error error => .fail (classify error)

-- Keep the state and the exception supplied by the checked host observer.
def matchStep (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (initial : σ) (event : js_dom.Event) (view : Str) : Option (Except ε Bool × σ) :=
  (checkedStep before host initial event view).map fun (outcome, after) =>
    (outcome.map Option.isSome, after)

theorem matches_refines (before : σ → σ)
    (host : σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ)
    (classify : ε → Error) (initial after : σ) (event : js_dom.Event) (selector : String)
    (view : Str) (wire : Except ε BrowserBoundary.Wire) (outcome : Except ε BrowserBoundary.U32)
    (decoded : AeneasBorrowedText.decode view = some selector)
    (observed : host (before initial) (arguments event selector) = (wire, after))
    (checked : checkedOutcome (arguments event selector) wire = some outcome)
    (agrees : js_dom.dom_closest event.raw view = sourceHost classify outcome) :
    matchStep before host initial event view = some ((outcome.map wrap).map Option.isSome, after) ∧
    TodoMvcModel.«matches» event view = matchOutcome classify ((outcome.map wrap).map Option.isSome) := by
  obtain ⟨step, source⟩ := closest_refines before host classify initial after event view selector wire outcome
    decoded observed checked agrees
  constructor
  · simp only [matchStep, step, Option.map_some]
  · rw [AeneasTodoBeginEdit.matches_from_closest, source]
    cases outcome with
    | error error => simp [sourceResult, matchOutcome, Except.map]
    | ok raw =>
      cases h : wrap raw <;> simp [sourceResult, matchOutcome, Except.map, h]

def afterLabel (observed : Except ε Bool × σ) (onLabel : σ → Except ε Unit × σ) :
    Except ε Unit × σ :=
  match observed with
  | (.error error, after) => (.error error, after)
  | (.ok false, after) => (.ok (), after)
  | (.ok true, after) => onLabel after

theorem label_error_skips_target_and_keeps_state (error : ε) (after : σ)
    (onLabel : σ → Except ε Unit × σ) :
    afterLabel (.error error, after) onLabel = (.error error, after) := rfl

theorem label_miss_skips_target_and_keeps_state (after : σ)
    (onLabel : σ → Except ε Unit × σ) :
    afterLabel (.ok false, after) onLabel = (.ok (), after) := rfl

theorem label_hit_passes_post_host_state (after : σ) (onLabel : σ → Except ε Unit × σ) :
    afterLabel (.ok true, after) onLabel = onLabel after := rfl

theorem begin_edit_failed_label (app : App) (event : js_dom.Event) (error : Error)
    (failed : TodoMvcModel.«matches» event label = .fail error) :
    TodoMvcModel.begin_edit app event = .fail error := by
  unfold label at failed
  simp [AeneasTodoBeginEdit.source_begin_edit, failed]

#print axioms label_bytes
#print axioms matches_refines
#print axioms label_error_skips_target_and_keeps_state
#print axioms label_miss_skips_target_and_keeps_state
#print axioms label_hit_passes_post_host_state
#print axioms begin_edit_failed_label

end AeneasTodoClosestCaller
