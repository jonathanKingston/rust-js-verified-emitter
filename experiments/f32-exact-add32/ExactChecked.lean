import ExactArtifactProof
import ExactAdd32Bridge

namespace Vetch.ExactChecked
open Vetch.Add32Fragment Vetch.PackedAdd Vetch.ExactAdd32Bridge Vetch.ExactArtifact

/-- The unchanged emitted add32 bytes pass the strict source checker and
their model returns the raw widened direct-f32 addition result. No
runtime trust parameter is needed for this *local model* theorem. -/
theorem exact_bytes_local_raw (a b : Float32.Model) :
    evaluate guardedAdd (.number (widenPacked a)) (.number (widenPacked b)) =
      some (widenPacked (Float32.Model.add a b)) :=
  exact_raw exact_recognized a b

/-- Check and evaluate directly from the included emitted module bytes. -/
def evaluateSource (src : String) (a b : Input) : Option Float.Model := do
  evaluate (← check src) a b

theorem emitted_raw (a b : Float32.Model) :
    evaluateSource exact (.number (widenPacked a)) (.number (widenPacked b)) =
      some (widenPacked (Float32.Model.add a b)) := by
  simp only [evaluateSource,exact_recognized]
  exact exact_bytes_local_raw a b

theorem emitted_reject_nonnumber (v : Input) :
    evaluateSource exact .nonNumber v = none ∧ evaluateSource exact v .nonNumber = none := by
  simp only [evaluateSource,exact_recognized]
  exact recognized_non_number exact_recognized v

/-- The modeled Number guard admits exactly the widened binary32 domain. -/
theorem accepts_iff_widened (n : Float.Model) :
    accepts (.number n) = true ↔ ∃ a : Float32.Model, n = widenPacked a := by
  constructor
  · intro h
    have fixed : n=roundNumber n := decide_eq_true_eq.mp h
    exact ⟨narrowPacked n, fixed.trans (denotation_fround n)⟩
  · intro h
    obtain ⟨a,rfl⟩ := h
    exact guard_accept a

theorem emitted_canonical_nan (a b : Float32.Model)
    (hn : Float32.Model.add a b = Float32.Model.pack .notANumber) :
    evaluateSource exact (.number (widenPacked a)) (.number (widenPacked b)) =
      some (Float.Model.pack .notANumber) := by
  rw [emitted_raw, hn, canonical_nan_raw]

/-- External ECMAScript statement, conditional on the still-open
runtime/refinement connection. In particular this is not a production
JsCore validation result. -/
theorem emitted_runtime_raw (realm : ExactRuntime) (a b : Float32.Model) :
    realm.run exact (.number (widenPacked a)) (.number (widenPacked b)) =
      some (widenPacked (Float32.Model.add a b)) :=
  runtime_raw realm exact_recognized a b

#print axioms emitted_raw
#print axioms emitted_reject_nonnumber
#print axioms accepts_iff_widened
#print axioms emitted_canonical_nan
#print axioms emitted_runtime_raw
end Vetch.ExactChecked
