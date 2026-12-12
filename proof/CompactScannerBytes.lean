import CompactScannerLoop
import CompactScannerText

/- Stage beside freshly emitted files. The byte preflight is independent of
these kernel equalities. No digest or input-derived program enters the proof. -/
namespace CompactScannerArtifact
open JsLoops CompactScanner

def javascript : Route → String
  | .llbc => include_str "scanner-llbc.mjs"
  | .aeneas => include_str "scanner-aeneas.mjs"

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem bytes_match (r : Route) : Text.render r = javascript r := by
  cases r <;> rfl

def execute (r : Route) (text : String) (fuel : Nat) (view p h : Value) : Except Fault Value :=
  if Text.render r = text then entry r fuel view p h else .error .stuck

theorem unrecognized (r : Route) (text : String) (fuel : Nat) (view p h : Value)
    (other : javascript r ≠ text) :
    execute r text fuel view p h = .error .stuck := by
  rw [execute, bytes_match, ite_eq_right other]

theorem scan_implements_spec (r : Route) (bs : List Nat) (p h k : Nat)
    (small : bs.length ≤ u32Max) (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    execute r (javascript r) (k + bs.length + 1) (.bytes bs) (.num p) (.num h) =
      ScannerJs.resultValue (ScannerJs.scanBytes bs p h) := by
  rw [execute, ite_eq_left (bytes_match r)]
  exact implements_spec r bs p h k small hp hh

/-- Includes a pending marker from the previous chunk. -/
theorem scan_overflow_iff (r : Route) (bs : List Nat) (p h k : Nat)
    (small : bs.length ≤ u32Max) (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    execute r (javascript r) (k + bs.length + 1) (.bytes bs) (.num p) (.num h) = .error .thrown ↔
      u32Max < h + ScannerSpec.markers true (ScannerSpec.context p ++ bs) := by
  rw [scan_implements_spec r bs p h k small hp hh, ScannerSpec.scanBytes_count _ _ _ hh]
  split <;> simp [ScannerJs.resultValue, *] <;> omega

/-- Phase safety needs space only for the markers actually encountered. -/
theorem scan_bounded_exact (r : Route) (bs : List Nat) (p h k : Nat)
    (small : bs.length ≤ u32Max) (valid : p ≤ 2)
    (fits : h + ScannerSpec.markers true (ScannerSpec.context p ++ bs) ≤ u32Max) :
    ∃ a b : Nat, a ≤ 2 ∧ b ≤ u32Max ∧
      execute r (javascript r) (k + bs.length + 1) (.bytes bs) (.num p) (.num h) =
        .ok (.record [(ScannerJs.phase, .num a), (ScannerJs.headings, .num b)]) := by
  have hp : p ≤ u32Max := Nat.le_trans valid (by decide)
  have hh : h ≤ u32Max := Nat.le_trans (Nat.le_add_right _ _) fits
  rw [scan_implements_spec r bs p h k small hp hh, ScannerSpec.scanBytes_count _ _ _ hh,
    ite_eq_left fits]
  exact ⟨_, _, Nat.le_trans (ScannerSpec.endPhase_le p bs) (by omega), fits, rfl⟩

end CompactScannerArtifact

#print axioms CompactScannerArtifact.bytes_match
#print axioms CompactScannerArtifact.unrecognized
#print axioms CompactScannerArtifact.scan_implements_spec
#print axioms CompactScannerArtifact.scan_overflow_iff
#print axioms CompactScannerArtifact.scan_bounded_exact
