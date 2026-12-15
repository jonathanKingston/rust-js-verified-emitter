import CompactScannerBytes
import ScannerValidation

/-! End-to-end results for the exact structured loops, under JsLoops stable
byte-view and natural-number assumptions. The model is the independently
generated MarkdownModel, shared with the original scanner proof. -/
set_option Aeneas.customDoElab false

namespace CompactScannerArtifact
open Aeneas Aeneas.Std JsLoops ScannerValidation CompactScanner

variable (route : Route)

def admitted : Value → Value → Value → Prop
  | .bytes bs, .num p, .num h => bs.length ≤ u32Max ∧ p ≤ u32Max ∧ h ≤ u32Max
  | _, _, _ => False

/-- The three ordered guards reject invalid modeled arguments before invoking the loop. -/
theorem scan_rejects (view phase count : Value) (fuel : Nat) (bad : ¬ admitted view phase count) :
    execute route (javascript route) fuel view phase count = .error .thrown := by
  rw [execute, ite_eq_left (bytes_match route)]
  cases view with
  | bytes bs =>
    by_cases small : bs.length ≤ u32Max
    · cases phase with
      | num p =>
        by_cases hp : p ≤ u32Max
        · cases count with
          | num h =>
            have large : h > u32Max := Nat.lt_of_not_ge fun hh => bad ⟨small, hp, hh⟩
            simp only [CompactScanner.entry, Nat.not_lt.mpr small, Nat.not_lt.mpr hp,
              large, ite_false, ite_true]
          | _ => simp only [CompactScanner.entry, Nat.not_lt.mpr small, Nat.not_lt.mpr hp, ite_false]
        · simp only [CompactScanner.entry, Nat.not_lt.mpr small, Nat.lt_of_not_ge hp, ite_false, ite_true]
      | _ => simp only [CompactScanner.entry, Nat.not_lt.mpr small, ite_false]
    · simp only [CompactScanner.entry, Nat.lt_of_not_ge small, ite_true]
  | _ => rfl

theorem scan_implements_model (chunk : Slice U8) (p h : U32) (k : Nat)
    (small : chunk.length ≤ U32.max) :
    execute route (javascript route) (k + chunk.length + 1) (.bytes (bytesOf chunk)) (.num p.val) (.num h.val) =
      toJs (MarkdownModel.scan chunk p h) := by
  rw [model_spec chunk p h small, ← bytesOf_length]
  exact scan_implements_spec route _ _ _ k (by rw [bytesOf_length]; unfold u32Max; scalar_tac)
    (by unfold u32Max; scalar_tac) (by unfold u32Max; scalar_tac)

theorem scan_bounded (chunk : Slice U8) (p h : U32) (k : Nat)
    (small : chunk.length ≤ U32.max) (valid : p.val ≤ 2)
    (room : h.val + chunk.length ≤ U32.max) :
    ∃ a b : Nat, a ≤ 2 ∧
      execute route (javascript route) (k + chunk.length + 1) (.bytes (bytesOf chunk)) (.num p.val) (.num h.val) =
        .ok (.record [(ScannerJs.phase, .num a), (ScannerJs.headings, .num b)]) := by
  have bounded := _root_.scan_bounded chunk p h valid room
  rw [scan_implements_model route chunk p h k small]
  cases hr : MarkdownModel.scan chunk p h with
  | ret s =>
    rw [hr] at bounded
    exact ⟨s.phase.val, s.headings.val, (WP.spec_ok s).mp bounded, by
      show toJs (Result.ok s) = _
      simp [toJs]⟩
  | vis e cont => rw [hr] at bounded; exact absurd bounded (by simp [WP.spec_vis])
  | div => rw [hr] at bounded; exact absurd bounded (by simp [WP.spec_div])

open ScannerJs ScannerSpec

def stream (route : Route) : List (List Nat) → Nat → Nat → Except Fault Value
  | [], p, h => resultValue (some (p, h))
  | c :: cs, p, h =>
    resume (execute route (javascript route) (0 + c.length + 1) (.bytes c) (.num p) (.num h)) (stream route cs)

theorem stream_implements_spec (chunks : List (List Nat)) (p h : Nat)
    (small : ∀ c ∈ chunks, c.length ≤ u32Max) (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    stream route chunks p h = resultValue (scanBytes chunks.flatten p h) := by
  induction chunks generalizing p h with
  | nil => rfl
  | cons c cs ih =>
    rw [stream, scan_implements_spec route c p h 0 (small c (by simp)) hp hh, List.flatten_cons,
      scanBytes_append]
    have count := scanBytes_count c p h hh
    cases hs : scanBytes c p h with
    | none => rfl
    | some r =>
      obtain ⟨p', h'⟩ := r
      simp only [resultValue, resume, stateOf_record]
      rw [hs] at count
      split at count
      · simp only [Option.some.injEq, Prod.mk.injEq] at count
        obtain ⟨rfl, rfl⟩ := count
        exact ih _ _ (fun c' m => small c' (by simp [m]))
          (Nat.le_trans (endPhase_le p c) (max_le hp (by decide))) (by assumption)
      · cases count

theorem stream_counts_markers (chunks : List (List Nat))
    (small : ∀ c ∈ chunks, c.length ≤ u32Max) :
    stream route chunks 0 0 =
      if markers true chunks.flatten ≤ u32Max then
        .ok (.record [(phase, .num (endPhase 0 chunks.flatten)),
          (headings, .num (markers true chunks.flatten))])
      else .error .thrown := by
  have zero : (0 : Nat) ≤ u32Max := Nat.zero_le _
  rw [stream_implements_spec route chunks 0 0 small zero zero, scanBytes_count _ _ _ zero]
  simp only [context, ite_true, List.nil_append, Nat.zero_add]
  split <;> rfl

end CompactScannerArtifact

#print axioms CompactScannerArtifact.scan_rejects
#print axioms CompactScannerArtifact.scan_implements_model
#print axioms CompactScannerArtifact.scan_bounded
#print axioms CompactScannerArtifact.stream_implements_spec
#print axioms CompactScannerArtifact.stream_counts_markers
