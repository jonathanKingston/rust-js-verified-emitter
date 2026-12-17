import MixedRound

namespace Vetch.Gap27
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound

def aligned (s t : UnpackedFloat.Sign) (a b d : Nat) : Int :=
  s.apply (a:Int) + t.apply ((b <<< d : Nat):Int)

theorem aligned_bounds (s t : UnpackedFloat.Sign) (a b d : Nat)
    (ha : a < 2^24) (hb : b < 2^24) (hd : d ≤ 26) :
    -(2^51 : Int) < aligned s t a b d ∧ aligned s t a b d < (2^51 : Int) := by
  have pow : 2^d ≤ 2^26 := Nat.pow_le_pow_right (by decide) hd
  have shifted : b <<< d < 2^50 := by
    rw [Nat.shiftLeft_eq]
    have up := Nat.mul_le_mul_left b pow
    omega
  unfold aligned
  generalize (b <<< d) = z at shifted ⊢
  cases s <;> cases t <;> simp only [Sign.apply] <;> omega

theorem align_native (f : Format) (s t : UnpackedFloat.Sign) (a b d : Nat)
    (e : Int) (ha : 0<a) (hb : 0<b) :
    add f (.finite s a e ha) (.finite t b (e+d) hb) =
      normalize f (aligned s t a b d) e .positive := by
  have mn : min e (e+(d:Int)) = e := Int.min_eq_left (by omega)
  have sub : (e+(d:Int)-e).toNat=d := by simp only [show e+(d:Int)-e=(d:Int) by omega, Int.toNat_natCast]
  simp only [add, mn, decreaseExponent, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero,
    Int.natCast_zero, Int.sub_zero, sub, aligned]

theorem scale_aligned (s t : UnpackedFloat.Sign) (a b d : Nat) :
    aligned s t (a <<< 29) (b <<< 29) d = aligned s t a b d * (2^29:Int) := by
  have swap : (b <<< 29) <<< d = (b <<< d) <<< 29 := by
    rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, Nat.add_comm 29 d]
  rw [aligned, swap]
  cases s <;> cases t <;> simp only [aligned, Sign.apply, Nat.shiftLeft_eq, Int.natCast_mul,
    Int.natCast_pow] <;> omega

theorem round_pad_commute_exact (f : Format) (s : UnpackedFloat.Sign)
    (m k : Nat) (e : Int) (hm : 0<m)
    (fits : f.targetExponent (totalExponent m e) ≤ e) :
    round f s (m <<< k) (e-k) = round f s m e := by
  let t := f.targetExponent (totalExponent m e)
  by_cases h : t ≤ e-k
  · exact exact_padding_invariant f s m k e hm h
  · let p := (e-t).toNat
    let q := (t-(e-k)).toNat
    have shiftEq : p+q=k := by omega
    have expEq : t-(q:Int)=e-k := by omega
    have scale : e-(p:Int)=t := by omega
    have total := total_padding m p e hm
    rw [scale] at total
    have canonical : f.targetExponent (totalExponent (m <<< p) t) = t := by
      rw [total]
    have pad := padded_round_canonical f s (m <<< p) t q
      (Nat.shiftLeft_pos_iff.mpr hm) canonical
    rw [← Nat.shiftLeft_add, shiftEq, expEq] at pad
    have base := exact_round f s m e hm fits
    exact pad.trans base.symm

theorem fits51 (m : Nat) (e : Int) (hm : 0<m) (bits : m<2^51) (lo : -149 ≤ e) :
    Format.binary64.targetExponent (totalExponent m e) ≤ e := by
  exact binary64_fits m e hm (by omega) (by omega)

/-- Signed exact dyadic normalization preserves zero padding, including zero. -/
theorem normalize64_scale (n e : Int)
    (lower : -(2^51 : Int) < n) (upper : n < (2^51 : Int)) (lo : -149 ≤ e) :
    normalize Format.binary64 (n*(2^29:Int)) (e-29) .positive =
    normalize Format.binary64 n e .positive := by
  by_cases zero : n = 0
  · simp [normalize, zero]
  · by_cases positive : 0 < n
    · have pscaled : 0 < n*(2^29:Int) := by omega
      rw [normalize, normalize, Int.compare_eq_gt.mpr positive, Int.compare_eq_gt.mpr pscaled]
      have equiv : (n*(2^29:Int)).toNat = n.toNat <<< 29 := by
        rw [Int.toNat_mul (by omega) (by decide), Nat.shiftLeft_eq]
        rfl
      rw [equiv]
      have hm : 0 < n.toNat := by omega
      have bits : n.toNat < 2^51 := by omega
      exact round_pad_commute_exact Format.binary64 .positive n.toNat 29 e hm (fits51 _ _ hm bits lo)
    · have negative : n < 0 := by omega
      have nscaled : n*(2^29:Int) < 0 := by omega
      rw [normalize, normalize, Int.compare_eq_lt.mpr negative, Int.compare_eq_lt.mpr nscaled]
      have equiv : (-(n*(2^29:Int))).toNat = (-n).toNat <<< 29 := by
        rw [← Int.neg_mul, Int.toNat_mul (by omega) (by decide), Nat.shiftLeft_eq]
        rfl
      rw [equiv]
      have hm : 0 < (-n).toNat := by omega
      have bits : (-n).toNat < 2^51 := by omega
      exact round_pad_commute_exact Format.binary64 .negative (-n).toNat 29 e hm (fits51 _ _ hm bits lo)

end Vetch.Gap27

namespace Vetch.Gap27
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open Vetch.MixedRound

/-- For ordered normal inputs with an exponent gap at most 26, the
    actual binary64 sum of the actual widened values is the exact signed
    dyadic sum, normalized on the common source lattice. Either sign and
    exact cancellation are covered. -/
theorem widened_add_align (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23)
    (lo : -149 ≤ e) (hd : d ≤ 26) (_hi : e+d ≤ 104) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    add Format.binary64 (wide x) (wide y) =
      normalize Format.binary64 (aligned s t a b d) e .positive := by
  dsimp only [wide]
  rw [widen_normal_signed s a e ha la lo, widen_normal_signed t b (e+d) hb lb (by omega)]
  rw [show (e+(d:Int))-29 = (e-29)+(d:Int) by omega]
  rw [align_native, scale_aligned]
  have ba := (Nat.log2_eq_iff (by omega : a ≠ 0)).mp la
  have bb := (Nat.log2_eq_iff (by omega : b ≠ 0)).mp lb
  obtain ⟨lower, upper⟩ := aligned_bounds s t a b d (by omega) (by omega) hd
  exact normalize64_scale _ _ lower upper lo

/-- At the complementary gap, the smaller coefficient is strictly under
    1/8 of the larger operand's ULP, in the common integer scale.
    This alone is not a theorem about binary64 rounding error. -/
theorem gap27_distance (small d : Nat) (h : small<2^24) (g : 27≤d) :
    8 * small < 2^d := by
  have p : 2^27 ≤ 2^d := Nat.pow_le_pow_right (by decide) g
  omega

#print axioms widened_add_align
#print axioms gap27_distance
end Vetch.Gap27
