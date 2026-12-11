import Std

namespace CoreExternalRemove

/- Ordered model for a single iteration, with external identities and host
   errors supplied by the observer. The LLBC witness, JS comparisons and
   restricted Oxc syntax are checked by their separate executable tests. -/
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def bind (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β :=
  fun state =>
    let (outcome, current) := first state
    match outcome with
    | .error failure => (.error failure, current)
    | .ok value => next value current

def removeThenCall
    (capture : Effect σ ε κ) (bounds : κ → Effect σ ε Unit)
    (splice : κ → Effect σ ε ρ) (checkedCall : ρ → Effect σ ε Unit) :
    Effect σ ε Unit :=
  bind capture fun target =>
    bind (bounds target) fun _ =>
      bind (splice target) checkedCall

def iteration
    (captureRead : Effect σ ε κ) (isPositive : κ → Effect σ ε Bool)
    (captureWrite : Effect σ ε κ) (bounds : κ → Effect σ ε Unit)
    (splice : κ → Effect σ ε ρ) (checkedCall : ρ → Effect σ ε Unit) :
    Effect σ ε Unit :=
  bind captureRead fun view =>
    bind (isPositive view) fun positive =>
      if positive then removeThenCall captureWrite bounds splice checkedCall
      else fun state => (.ok (), state)

theorem false_length_skips_writable_capture
    (captureWrite : Effect σ ε κ) (bounds : κ → Effect σ ε Unit)
    (splice : κ → Effect σ ε ρ) (checkedCall : ρ → Effect σ ε Unit)
    (state guarded : σ) (view : κ) :
    iteration (fun _ => (.ok view, state)) (fun _ _ => (.ok false, guarded))
      captureWrite bounds splice checkedCall state = (.ok (), guarded) := rfl

theorem positive_length_uses_a_fresh_writable_capture
    (bounds : κ → Effect σ ε Unit) (splice : κ → Effect σ ε ρ)
    (checkedCall : ρ → Effect σ ε Unit) (initial observed captured : σ)
    (readonly writable : κ) :
    iteration (fun _ => (.ok readonly, initial)) (fun _ _ => (.ok true, observed))
      (fun _ => (.ok writable, captured)) bounds splice checkedCall initial =
        bind (bounds writable) (fun _ => bind (splice writable) checkedCall) captured := rfl

theorem bounds_error_precedes_splice
    (splice : κ → Effect σ ε ρ) (checkedCall : ρ → Effect σ ε Unit)
    (state failed : σ) (target : κ) (error : ε) :
    removeThenCall (fun _ => (.ok target, state)) (fun _ _ => (.error error, failed))
      splice checkedCall state = (.error error, failed) := rfl

theorem checked_call_error_preserves_removal
    (state committed : σ) (target : κ) (removed : ρ) (error : ε) :
    removeThenCall (fun _ => (.ok target, state)) (fun _ s => (.ok (), s))
      (fun _ _ => (.ok removed, committed)) (fun _ s => (.error error, s)) state =
        (.error error, committed) := rfl

def scopedEntry (guardApp : Effect σ ε κ) (guardCode guardHandle : Effect σ ε Unit)
    (privateCall : κ → Effect σ ε Unit) : Effect σ ε Unit :=
  bind guardApp fun app =>
    bind guardCode fun _ =>
      bind guardHandle fun _ =>
        privateCall app

theorem checked_entry_preserves_guard_order (guardHandle : Effect σ ε Unit)
    (privateCall : κ → Effect σ ε Unit) (app : κ) (start guarded failed : σ) (error : ε) :
    scopedEntry (fun _ => (.ok app, guarded)) (fun _ => (.error error, failed))
      guardHandle privateCall start = (.error error, failed) := rfl

theorem checked_entry_passes_same_identity (privateCall : κ → Effect σ ε Unit)
    (app : κ) (start final : σ) :
    scopedEntry (fun _ => (.ok app, start)) (fun _ => (.ok (), start))
      (fun _ => (.ok (), final)) privateCall start = privateCall app final := rfl

#print axioms checked_entry_preserves_guard_order
#print axioms checked_entry_passes_same_identity

#print axioms false_length_skips_writable_capture
#print axioms positive_length_uses_a_fresh_writable_capture
#print axioms bounds_error_precedes_splice
#print axioms checked_call_error_preserves_removal

end CoreExternalRemove
