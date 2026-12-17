import Std
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
namespace Vetch.ExactRound

theorem log_shift (m k : Nat) (hm : 0 < m) :
    (m <<< k).log2 = m.log2 + k := by
  have lo : 2^m.log2 ≤ m :=
    (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have hi : m < 2^(m.log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  have pk : 0 < 2^k := Nat.two_pow_pos _
  have hpos : 0 < m <<< k := Nat.shiftLeft_pos_iff.mpr hm
  apply Nat.eq_of_le_of_lt_succ
  · apply (Nat.le_log2 (by omega)).mpr
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_le_mul_right _ lo
  · apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.shiftLeft_eq, show m.log2 + k + 1 = m.log2 + 1 + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hi pk

theorem roundWithAccuracy_exact_canonical
    (fmt : Format) (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (canonical : fmt.targetExponent (totalExponent m e) = e) :
    roundWithAccuracy fmt s m e .exact = .finite s m e hm := by
  have pass : shiftToTargetExponent fmt m e .exact =
      (⟨m, false, false⟩, e) := by
    rw [shiftToTargetExponent, canonical]
    simp only [shiftToExponent, Int.sub_self, Int.toNat_zero, Int.natCast_zero,
      Int.add_zero]
    rfl
  simp only [roundWithAccuracy, pass, ExtendedMantissa.roundedMantissa,
    ExtendedMantissa.accuracy, Accuracy.roundToNearestEven, dite_eq_right (Nat.ne_of_gt hm)]

theorem exact_round (fmt : Format) (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (fits : fmt.targetExponent (totalExponent m e) ≤ e) :
    let t := fmt.targetExponent (totalExponent m e)
    let k := (e-t).toNat
    round fmt s m e = .finite s (m <<< k) t (Nat.shiftLeft_pos_iff.mpr hm) := by
  dsimp only
  let t := fmt.targetExponent (totalExponent m e)
  let k := (e-t).toNat
  have ek : (k : Int) = e-t := Int.toNat_of_nonneg (by omega)
  have same : totalExponent (m <<< k) t = totalExponent m e := by
    simp only [totalExponent, log_shift m k hm, Int.natCast_add]
    omega
  unfold round
  change roundWithAccuracy fmt s (m <<< k) (e-k) .exact =
    .finite s (m <<< k) t _
  rw [show e - (k:Int) = t by omega]
  have target : fmt.targetExponent (totalExponent (m <<< k) t) = t := by rw [same]
  exact roundWithAccuracy_exact_canonical fmt s (m <<< k) t
    (Nat.shiftLeft_pos_iff.mpr hm) target

theorem binary64_fits (m : Nat) (e : Int) (hm : 0 < m)
    (bits : m < 2^53) (range : -1074 ≤ e) :
    Format.binary64.targetExponent (totalExponent m e) ≤ e := by
  have l := (Nat.log2_lt (by omega)).mpr bits
  change max ((m.log2 : Int) + 1 + e - 53) (-1074) ≤ e
  omega

theorem restore_padding (m k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy (m <<< k) .exact) >>> k =
      ExtendedMantissa.ofMantissaAndAccuracy m .exact := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change Nat.repeat ExtendedMantissa.shiftRightOne (k+1)
      (ExtendedMantissa.ofMantissaAndAccuracy (m <<< (k+1)) .exact) = _
    rw [Nat.repeat.eq_2, show k+1=1+k by omega, Nat.shiftLeft_add]
    have ii := ih (m <<< 1)
    change Nat.repeat ExtendedMantissa.shiftRightOne k
      (ExtendedMantissa.ofMantissaAndAccuracy ((m <<< 1) <<< k) .exact) =
      ExtendedMantissa.ofMantissaAndAccuracy (m <<< 1) .exact at ii
    rw [ii]
    simp [Nat.shiftLeft_eq, ExtendedMantissa.shiftRightOne,
      ExtendedMantissa.ofMantissaAndAccuracy]

theorem padded_round_canonical
    (fmt : Format) (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (k : Nat)
    (hm : 0 < m)
    (canonical : fmt.targetExponent (totalExponent m e) = e) :
    round fmt s (m <<< k) (e-k) = .finite s m e hm := by
  have pad : fmt.targetExponent (totalExponent (m <<< k) (e-k)) = e := by
    have same : totalExponent (m <<< k) (e-k) = totalExponent m e := by
      simp only [totalExponent, log_shift m k hm, Int.natCast_add]
      omega
    rw [same, canonical]
  have drop : ((e - (k:Int) - e).toNat) = 0 := Int.toNat_eq_zero.mpr (by omega)
  unfold round
  rw [pad]
  simp only [decreaseExponent, drop, Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero]
  have first : shiftToTargetExponent fmt (m <<< k) (e-k) .exact =
      (ExtendedMantissa.ofMantissaAndAccuracy m .exact, e) := by
    rw [shiftToTargetExponent, pad]
    have sz : (e - (e-(k:Int))).toNat = k := by
      rw [show e - (e-(k:Int)) = (k:Int) by omega, Int.toNat_natCast]
    simp only [shiftToExponent, sz, restore_padding]
    congr 1
    omega
  have second : shiftToTargetExponent fmt m e .exact =
      (ExtendedMantissa.ofMantissaAndAccuracy m .exact, e) := by
    rw [shiftToTargetExponent, canonical]
    simp only [shiftToExponent, Int.sub_self, Int.toNat_zero, Int.natCast_zero, Int.add_zero]
    rfl
  simp only [roundWithAccuracy, first, second, ExtendedMantissa.ofMantissaAndAccuracy,
    ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
    Accuracy.roundToNearestEven, dite_eq_right (Nat.ne_of_gt hm)]

#print axioms padded_round_canonical
#print axioms exact_round
end Vetch.ExactRound

namespace Vetch.ExactRound
theorem normal32_target (m : Nat) (e : Int) (lg : m.log2=23) (lo : -149 ≤ e) :
    Format.binary32.targetExponent (totalExponent m e) = e := by
  change max ((m.log2:Int) + 1 + e - 24) (-149) = e
  omega

theorem normal32_widen_target (m : Nat) (e : Int)
    (lg : m.log2=23) (lo : -149 ≤ e) :
    Format.binary64.targetExponent (totalExponent m e) = e - 29 := by
  change max ((m.log2:Int) + 1 + e - 53) (-1074) = e - 29
  omega

theorem widen_normal (m : Nat) (e : Int) (hm : 0 < m) (lg : m.log2=23) (lo : -149 ≤ e) :
    round Format.binary64 .positive m e =
      .finite .positive (m <<< 29) (e-29) (Nat.shiftLeft_pos_iff.mpr hm) := by
  have target := normal32_widen_target m e lg lo
  have bound : Format.binary64.targetExponent (totalExponent m e) ≤ e := by omega
  have h := exact_round Format.binary64 .positive m e hm bound
  dsimp only at h
  rw [target, show (e - (e-29)).toNat = 29 by omega] at h
  exact h

theorem add_positive_aligned (f : Format) (a b : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) :
    add f (.finite .positive a e ha) (.finite .positive b e hb) =
      round f .positive (a+b) e := by
  simp only [add, Int.min_self, decreaseExponent, Int.sub_self, Int.toNat_zero,
    Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero, normalize, Sign.apply]
  have pos : (0:Int) < (a:Int)+(b:Int) := by omega
  rw [Int.compare_eq_gt.mpr pos]
  congr 1

/-- Two positive normal binary32 mantissas of the same lattice exponent
    whose sum is even. Checked against actual UnpackedFloat add/round. -/
theorem add_same_binade_even
    (a b c : Nat) (e : Int) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (la : a.log2=23) (lb : b.log2=23) (lc : c.log2=23)
    (sum : a+b = c*2) (lo : -149 ≤ e) (_hi : e ≤ 103) :
    let x : UnpackedFloat := .finite .positive a e ha
    let y : UnpackedFloat := .finite .positive b e hb
    let widen : UnpackedFloat → UnpackedFloat := fun
      | .finite s m exp _ => round Format.binary64 s m exp
      | v => v
    let narrow : UnpackedFloat → UnpackedFloat := fun
      | .finite s m exp _ => round Format.binary32 s m exp
      | v => v
    narrow (add Format.binary64 (widen x) (widen y)) =
      add Format.binary32 x y := by
  dsimp only
  rw [widen_normal a e ha la lo, widen_normal b e hb lb lo]
  rw [add_positive_aligned, add_positive_aligned]
  have c32 := normal32_target c (e+1) lc (by omega)
  have c64base := normal32_widen_target c (e+1) lc (by omega)
  have c64 : Format.binary64.targetExponent (totalExponent (c <<< 29) (e+1-29)) = e+1-29 := by
    have same : totalExponent (c <<< 29) (e+1-29) = totalExponent c (e+1) := by
      simp only [totalExponent, log_shift c 29 hc, Int.natCast_add]
      omega
    rw [same, c64base]
  have sum32 : a+b = c <<< 1 := by simpa [Nat.shiftLeft_eq] using sum
  have sum64 : (a <<< 29) + (b <<< 29) = (c <<< 29) <<< 1 := by
    simp only [Nat.shiftLeft_eq]
    omega
  have fold64 := padded_round_canonical Format.binary64 .positive
    (c <<< 29) (e+1-29) 1 (Nat.shiftLeft_pos_iff.mpr hc) c64
  rw [sum64, show e-29 = (e+1-29)-(1:Nat) by omega, fold64]
  dsimp only
  have fold32 := padded_round_canonical Format.binary32 .positive c (e+1) 1 hc c32
  have fold32' : round Format.binary32 .positive (c <<< 1) e =
      .finite .positive c (e+1) hc := by simpa only [show e+1-(1:Nat) = e by omega] using fold32
  rw [sum32, fold32']
  exact padded_round_canonical Format.binary32 .positive c (e+1) 29 hc c32

#print axioms add_same_binade_even
end Vetch.ExactRound
