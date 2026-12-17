import RoundPadding

namespace Vetch.LargeGap
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding

/-- Exact readout of all actual ExtendedMantissa state after right shifting:
the quotient, half-way bit and nonzero lower remainder. -/
theorem shift_exact_bits (m k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1) =
        ⟨m / 2^(k+1), m / 2^k % 2 != 0, m % 2^k != 0⟩ := by
  induction k with
  | zero =>
    change ExtendedMantissa.shiftRightOne ⟨m,false,false⟩ = _
    simp [ExtendedMantissa.shiftRightOne, Nat.mod_one]
  | succ k ih =>
    change Nat.repeat ExtendedMantissa.shiftRightOne (k+1+1) _ = _
    rw [Nat.repeat.eq_2]
    change ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).shiftRightOne = _
    rw [ih]
    have q : m / 2^(k+1) / 2 = m / 2^(k+1+1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have sticky : ((m / 2^k % 2 != 0) || (m % 2^k != 0)) =
        (m % 2^(k+1) != 0) := by
      rw [Nat.pow_succ, Nat.mod_mul]
      by_cases h : m / 2^k % 2 = 0
      · simp [h]
      · have one : m / 2^k % 2 = 1 := by omega
        simp [one]
    simp only [ExtendedMantissa.shiftRightOne, q, sticky]

#print axioms shift_exact_bits
end Vetch.LargeGap

namespace Vetch.LargeGap
open Float.Model.UnpackedFloat

/-- Actual RNE on a fixed lattice has absolute error at most half of the
new ULP, measured in the unshifted integer lattice. -/
theorem mantissa_error (m k : Nat) :
    let rounded := ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).roundedMantissa
    rounded * 2^(k+1) ≤ m + 2^k ∧ m ≤ rounded * 2^(k+1) + 2^k := by
  have decomp : m = (m / (2^k*2)) * (2^k*2) + (m % 2^k + 2^k * (m/2^k%2)) := by
    rw [← Nat.mod_mul]
    exact (Nat.div_add_mod m _).symm.trans (by rw [Nat.mul_comm])
  have l : m % 2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have bit : m / 2^k % 2 = 0 ∨ m / 2^k % 2 = 1 := by omega
  simp only [shift_exact_bits, Nat.pow_succ]
  generalize hk : 2^k = p at decomp l bit ⊢
  generalize qh : m/(p*2) = q at decomp ⊢
  generalize rh : m%p = r at decomp l ⊢
  generalize bh : m/p%2 = b at decomp bit ⊢
  rcases bit with h|h <;> rw [h] at decomp ⊢
  · by_cases z : r=0
    · rw [z] at decomp ⊢
      simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven]
      omega
    · have sticky : (r != 0) = true := by simpa using z
      rw [sticky]
      simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven]
      omega
  · by_cases z : r=0
    · rw [z] at decomp ⊢
      have qbit : q%2=0 ∨ q%2=1 := by omega
      rcases qbit with hq|hq <;>
        simp [hq, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
          Accuracy.roundToNearestEven, Nat.add_mul] <;> omega
    · have sticky : (r != 0) = true := by simpa using z
      rw [sticky]
      simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, Nat.add_mul]
      omega

#print axioms mantissa_error
end Vetch.LargeGap

namespace Vetch.LargeGap
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat

theorem strict_midpoint_unique (m k c r : Nat)
    (above : c*2^(k+1) < m+2^k)
    (below : m < c*2^(k+1)+2^k)
    (rAbove : m ≤ r*2^(k+1)+2^k)
    (rBelow : r*2^(k+1) ≤ m+2^k) :
    r=c := by
  have full : 2^(k+1) = 2^k+2^k := by rw [Nat.pow_succ]; omega
  rcases Nat.lt_trichotomy r c with h|h|h
  · have up := Nat.mul_le_mul_right (2^(k+1)) (show r+1≤c by omega)
    rw [Nat.add_mul, Nat.one_mul] at up
    omega
  · exact h
  · have up := Nat.mul_le_mul_right (2^(k+1)) (show c+1≤r by omega)
    rw [Nat.add_mul, Nat.one_mul] at up
    omega

/-- In an open half-ULP neighbourhood, fixed-lattice RNE returns the
specified center even when arbitrary existing low bits are present. -/
theorem nearest_center (m c k : Nat)
    (above : c*2^(k+1) < m+2^k)
    (below : m < c*2^(k+1)+2^k) :
    ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).roundedMantissa = c := by
  obtain ⟨upper, lower⟩ := mantissa_error m k
  exact strict_midpoint_unique _ _ _ _ above below lower upper

/-- This explicitly exposes the true rounding implementation's final
normalization after a strict-half-ULP rounding step. In particular the
center may be 2^24 at the *lower* f32 spacing just before a power of two;
the subsequent normalization shift is not silently omitted. -/
theorem round_at_strict_center
    (f : Format) (s : UnpackedFloat.Sign) (m c k : Nat) (e : Int)
    (target : f.targetExponent (totalExponent m e) = e+(k+1:Nat))
    (above : c*2^(k+1) < m+2^k)
    (below : m < c*2^(k+1)+2^k) :
    let (z, ze) := shiftToTargetExponent f c (e+(k+1:Nat)) .exact
    round f s m e =
      if h : z.mantissa = 0 then .zero s
      else .finite s z.mantissa ze (Nat.pos_of_ne_zero h) := by
  have neg : (e-(e+(k+1:Nat))).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
  have steps : ((e+(k+1:Nat))-e).toNat=k+1 := by omega
  have first : shiftToTargetExponent f m e .exact =
      ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1), e+(k+1:Nat)) := by
    rw [shiftToTargetExponent, target]
    simp only [shiftToExponent, steps]
  unfold round
  rw [target]
  simp only [decreaseExponent, neg, Nat.shiftLeft_zero, Int.natCast_zero,
    Int.sub_zero, roundWithAccuracy, first, nearest_center m c k above below]

#print axioms strict_midpoint_unique
#print axioms round_at_strict_center
end Vetch.LargeGap

namespace Vetch.LargeGap
open Float.Model.UnpackedFloat

theorem rounded_bounds (m k : Nat) :
    let q := m/2^(k+1)
    let r := ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).roundedMantissa
    q ≤ r ∧ r ≤ q+1 := by
  simp only [shift_exact_bits]
  generalize m/2^(k+1) = q
  generalize (m/2^k%2 != 0) = half
  generalize (m%2^k != 0) = low
  cases half <;> cases low <;>
    simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven] <;> omega

#print axioms rounded_bounds
end Vetch.LargeGap

namespace Vetch.LargeGap
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat

/-- Explicit binary64 error bound *after* canonicalization. For a normal
retained quotient, represent the rounded result on the original lattice.
If a carry makes a 54-bit intermediate, final normalization halves its
mantissa and doubles its unit, preserving the bounded rounded value. -/
theorem binary64_error_normal
    (s : UnpackedFloat.Sign) (m k : Nat) (e : Int)
    (lo : -1074 ≤ e+(k+1:Nat))
    (target : Format.binary64.targetExponent (totalExponent m e) = e+(k+1:Nat))
    (qlo : 2^52 ≤ m/2^(k+1)) (qhi : m/2^(k+1) < 2^53) :
    ∃ (mant j : Nat) (pos : 0<mant),
      round Format.binary64 s m e = .finite s mant (e+j) pos ∧
      mant*2^j ≤ m+2^k ∧ m ≤ mant*2^j+2^k ∧ (j=k+1 ∨ j=k+2) := by
  let t := e+(k+1:Nat)
  let r := ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).roundedMantissa
  obtain ⟨errAbove, errBelow⟩ := mantissa_error m k
  obtain ⟨lower, upper⟩ := rounded_bounds m k
  change 2^52 ≤ m/2^(k+1) at qlo
  change m/2^(k+1) < 2^53 at qhi
  change r*2^(k+1) ≤ m+2^k at errAbove
  change m ≤ r*2^(k+1)+2^k at errBelow
  change m/2^(k+1) ≤ r at lower
  change r ≤ m/2^(k+1)+1 at upper
  have rlo : 2^52 ≤ r := by omega
  have rhi : r ≤ 2^53 := by omega
  have rh : 0<r := by omega
  have neg : (e-t).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
  have steps : (t-e).toNat=k+1 := by omega
  have first : shiftToTargetExponent Format.binary64 m e .exact =
      ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1), t) := by
    rw [shiftToTargetExponent, target]
    change shiftToExponent m e .exact t = _
    simp only [shiftToExponent, steps]
    rfl
  have staged : round Format.binary64 s m e = roundWithAccuracy Format.binary64 s m e .exact := by
    unfold round
    rw [target]
    change roundWithAccuracy Format.binary64 s (m <<< (e-t).toNat) (e-(e-t).toNat)
      .exact = _
    simp only [neg, Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero]
  by_cases carry : r=2^53
  · have targetFinal : Format.binary64.targetExponent (totalExponent r t) = t+1 := by
      rw [carry, totalExponent, Nat.log2_two_pow]
      change max (53+1+t-53) (-1074) = t+1
      omega
    have final : shiftToTargetExponent Format.binary64 r t .exact =
        (⟨2^52,false,false⟩, t+1) := by
      rw [shiftToTargetExponent, targetFinal, carry]
      have ss : ((t+1)-t).toNat=1 := by omega
      simp only [shiftToExponent, ss, Int.natCast_one]
      rfl
    refine ⟨2^52,k+2,by decide,?_,?_,?_,Or.inr rfl⟩
    · rw [staged]
      unfold roundWithAccuracy
      rw [first]
      change (let (z, ze) := shiftToTargetExponent Format.binary64 r t .exact
        if h : z.mantissa=0 then UnpackedFloat.zero s
        else UnpackedFloat.finite s z.mantissa ze (Nat.pos_of_ne_zero h)) = _
      rw [final]
      simp only [dite_eq_right (by decide : (2^52:Nat)≠0)]
      congr 1
      omega
    · have scaled : 2^(k+2)=(2^(k+1):Nat)*2 := by
        rw [show k+2=(k+1)+1 by omega, Nat.pow_succ]
      rw [scaled]
      rw [carry] at errAbove
      omega
    · have scaled : 2^(k+2)=(2^(k+1):Nat)*2 := by
        rw [show k+2=(k+1)+1 by omega, Nat.pow_succ]
      rw [scaled]
      rw [carry] at errBelow
      omega
  · have lg : r.log2=52 := (Nat.log2_eq_iff (by omega)).mpr ⟨rlo,by omega⟩
    have targetFinal : Format.binary64.targetExponent (totalExponent r t) = t := by
      change max ((r.log2:Int)+1+t-53) (-1074)=t
      omega
    have final : shiftToTargetExponent Format.binary64 r t .exact = (⟨r,false,false⟩,t) := by
      rw [shiftToTargetExponent, targetFinal]
      simp only [shiftToExponent, Int.sub_self, Int.toNat_zero, Int.natCast_zero, Int.add_zero]
      rfl
    refine ⟨r,k+1,rh,?_,errAbove,errBelow,Or.inl rfl⟩
    rw [staged]
    unfold roundWithAccuracy
    rw [first]
    change (let (z, ze) := shiftToTargetExponent Format.binary64 r t .exact
      if h : z.mantissa=0 then UnpackedFloat.zero s
      else UnpackedFloat.finite s z.mantissa ze (Nat.pos_of_ne_zero h)) = _
    rw [final]
    simp only [dite_eq_right (Nat.ne_of_gt rh)]
    rfl

#print axioms binary64_error_normal
end Vetch.LargeGap

namespace Vetch.LargeGap
/-- Signed-neighbourhood composition in one lattice. The exact sum lies
strictly within U/8 and the intermediate rounding error is at most U/8;
their total absolute displacement stays strictly under U/4, the worst
midpoint radius when the predecessor spacing at a power of two is U/2. -/
theorem composed_quarter_margin (exact rounded center ulp : Int)
    (lo : -ulp < 8*(exact-center)) (hi : 8*(exact-center)<ulp)
    (errLo : -ulp ≤ 8*(rounded-exact)) (errHi : 8*(rounded-exact)≤ulp) :
    -ulp < 4*(rounded-center) ∧ 4*(rounded-center)<ulp := by omega

#print axioms composed_quarter_margin
end Vetch.LargeGap
