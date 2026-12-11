import Std

namespace CoreExternalRecordCapture

/- Ordered host model for one schema field observation. A successful getter
   returns an opaque identity and its resulting state. JavaScript property
   semantics and the Oxc lowering remain separate from this model. -/
abbrev Getter (σ ε α : Type) := σ → Except ε α × σ

def twoCaptures (observe : Getter σ ε α) (between : σ → σ)
    (initial : σ) : Except ε (α × α) × σ :=
  let (first, afterFirst) := observe initial
  match first with
  | .error error => (.error error, afterFirst)
  | .ok old =>
    let (second, afterSecond) := observe (between afterFirst)
    match second with
    | .error error => (.error error, afterSecond)
    | .ok current => (.ok (old, current), afterSecond)

theorem separate_capture_observes_replacement
    (observe : Getter σ ε α) (replace : σ → σ)
    (initial afterFirst afterSecond : σ) (old current : α)
    (first : observe initial = (.ok old, afterFirst))
    (second : observe (replace afterFirst) = (.ok current, afterSecond)) :
    twoCaptures observe replace initial = (.ok (old, current), afterSecond) := by
  unfold twoCaptures
  rw [first]
  dsimp only
  rw [second]

theorem first_getter_error_skips_replacement_and_recapture
    (observe : Getter σ ε α) (replace : σ → σ) (initial afterFailure : σ)
    (original : ε) (failure : observe initial = (.error original, afterFailure)) :
    twoCaptures observe replace initial = (.error original, afterFailure) := by
  unfold twoCaptures
  rw [failure]

theorem recapture_error_keeps_replacement_state_and_error
    (observe : Getter σ ε α) (replace : σ → σ)
    (initial afterFirst afterFailure : σ) (old : α) (original : ε)
    (first : observe initial = (.ok old, afterFirst))
    (second : observe (replace afterFirst) = (.error original, afterFailure)) :
    twoCaptures observe replace initial = (.error original, afterFailure) := by
  unfold twoCaptures
  rw [first]
  dsimp only
  rw [second]

#print axioms separate_capture_observes_replacement
#print axioms first_getter_error_skips_replacement_and_recapture
#print axioms recapture_error_keeps_replacement_state_and_error

end CoreExternalRecordCapture
