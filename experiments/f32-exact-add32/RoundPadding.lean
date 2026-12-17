import Gap27

namespace Vetch.RoundPadding
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27

theorem repeat_add {α : Type} (f : α → α) (x : α) (k r : Nat) :
    Nat.repeat f (k+r) x = Nat.repeat f r (Nat.repeat f k x) := by
  induction r with
  | zero => simp only [Nat.add_zero, Nat.repeat.eq_1]
  | succ r ih =>
    rw [Nat.add_succ, Nat.repeat.eq_2, Nat.repeat.eq_2, ih]

/-- Identical discarded-bit state (not merely identical mantissas). After
    discarding k padded zero bits, the remaining r steps compute the same
    round and sticky bits from the original significand. -/
theorem discard_padded (m k r : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy (m <<< k) .exact) >>> (k+r) =
      (ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> r := by
  have pad := restore_padding m k
  change Nat.repeat ExtendedMantissa.shiftRightOne k
    (ExtendedMantissa.ofMantissaAndAccuracy (m <<< k) .exact) =
      ExtendedMantissa.ofMantissaAndAccuracy m .exact at pad
  change Nat.repeat ExtendedMantissa.shiftRightOne (k+r) _ =
    Nat.repeat ExtendedMantissa.shiftRightOne r _
  rw [repeat_add, pad]

/-- Arbitrary format rounding of an exact positive magnitude is invariant
    under inserting k trailing zero bits and reducing the scale by k.
    For a rightward target, identify both iterations of the actual
    Lean round function, including arbitrary round/sticky tails. -/
theorem round_padding (f : Format) (s : UnpackedFloat.Sign)
    (m k : Nat) (e : Int) (hm : 0<m) :
    round f s (m <<< k) (e-k) = round f s m e := by
  let t := f.targetExponent (totalExponent m e)
  by_cases fits : t ≤ e
  · exact round_pad_commute_exact f s m k e hm fits
  · have targetPad : f.targetExponent (totalExponent (m <<< k) (e-k)) = t := by
      rw [total_padding m k e hm]
    have dp : (e-(k:Int)-t).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    have db : (e-t).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    have step : shiftToTargetExponent f (m <<< k) (e-k) .exact =
        shiftToTargetExponent f m e .exact := by
      rw [shiftToTargetExponent, shiftToTargetExponent, targetPad]
      change shiftToExponent (m <<< k) (e-k) .exact t = shiftToExponent m e .exact t
      have drops : (t-(e-(k:Int))).toNat = k+(t-e).toNat := by omega
      have freeze : e-(k:Int)+((t-(e-(k:Int))).toNat: Int) = e+((t-e).toNat:Int) := by omega
      simp only [shiftToExponent]
      have bitEq := discard_padded m k (t-e).toNat
      exact Prod.ext (by simpa only [drops] using bitEq) freeze
    unfold round
    rw [targetPad]
    change roundWithAccuracy f s ((decreaseExponent (m <<< k) (e-k) t).1)
        ((decreaseExponent (m <<< k) (e-k) t).2) .exact =
      roundWithAccuracy f s ((decreaseExponent m e t).1)
        ((decreaseExponent m e t).2) .exact
    simp only [decreaseExponent, dp, db, Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero]
    unfold roundWithAccuracy
    rw [step]

#print axioms round_padding
end Vetch.RoundPadding

namespace Vetch.RoundPadding
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27

theorem round64_then_round32 (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) (hm : 0<m) (bits : m<2^51) (lo : -149≤e) :
    narrow (round Format.binary64 s m e) = round Format.binary32 s m e := by
  let t := Format.binary64.targetExponent (totalExponent m e)
  let k := (e-t).toNat
  have fit : t ≤ e := fits51 m e hm bits lo
  have exp : e-(k:Int)=t := by omega
  have base := exact_round Format.binary64 s m e hm fit
  dsimp only at base
  rw [base]
  change round Format.binary32 s (m <<< k) t = round Format.binary32 s m e
  rw [← exp]
  exact round_padding Format.binary32 s m k e hm

/-- The signed normalization path includes exact cancellation and either
    sign. As before, these are unpacked model operations. -/
theorem normalize64_then_normalize32 (n e : Int)
    (lower : -(2^51 : Int)<n) (upper : n<(2^51 : Int)) (lo : -149≤e) :
    narrow (normalize Format.binary64 n e .positive) =
      normalize Format.binary32 n e .positive := by
  by_cases zero : n=0
  · simp [normalize, narrow, zero]
  · by_cases pos : 0<n
    · simp only [normalize, Int.compare_eq_gt.mpr pos]
      exact round64_then_round32 .positive n.toNat e (by omega) (by omega) lo
    · have neg : n<0 := by omega
      simp only [normalize, Int.compare_eq_lt.mpr neg]
      exact round64_then_round32 .negative (-n).toNat e (by omega) (by omega) lo

/-- For two finite normal positive or negative binary32 input significands
    with ordered lattice exponents e and e+d and d≤26, the Lean unpacked
    binary64-add-then-binary32-round model agrees exactly with direct
    binary32 addition, including arbitrary ties and cancellation.
    The upper exponent bound makes the input values finite. The result is
    still *unpacked*; pack/unpack and overflow encoding are separate. -/
theorem add_gap_le26
    (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23)
    (lo : -149≤e) (hd : d≤26) (hi : e+d≤104) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  dsimp only
  rw [widened_add_align s t a b d e ha hb la lb lo hd hi, align_native Format.binary32]
  have ba := (Nat.log2_eq_iff (by omega : a ≠ 0)).mp la
  have bb := (Nat.log2_eq_iff (by omega : b ≠ 0)).mp lb
  obtain ⟨lower, upper⟩ := aligned_bounds s t a b d (by omega) (by omega) hd
  exact normalize64_then_normalize32 _ _ lower upper lo

#print axioms normalize64_then_normalize32
#print axioms add_gap_le26
end Vetch.RoundPadding
