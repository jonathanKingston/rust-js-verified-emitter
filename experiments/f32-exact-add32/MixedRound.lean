import ExactRound

namespace Vetch.MixedRound
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound

theorem total_padding (m k : Nat) (e : Int) (hm : 0 < m) :
    totalExponent (m <<< k) (e-k) = totalExponent m e := by
  simp only [totalExponent, log_shift m k hm, Int.natCast_add]
  omega

/-- If both dually scaled representations require no rounding, switching
    to the representation with extra zero bits does not change rounding. -/
theorem exact_padding_invariant (f : Format) (s : UnpackedFloat.Sign)
    (m k : Nat) (e : Int) (hm : 0 < m)
    (fits : f.targetExponent (totalExponent m e) ≤ e-k) :
    round f s (m <<< k) (e-k) = round f s m e := by
  let t := f.targetExponent (totalExponent m e)
  have same := total_padding m k e hm
  have fitPad : f.targetExponent (totalExponent (m <<< k) (e-k)) ≤ e-k := by rwa [same]
  have fitBase : t ≤ e := by omega
  have p := exact_round f s (m <<< k) (e-k) (Nat.shiftLeft_pos_iff.mpr hm) fitPad
  have q := exact_round f s m e hm fitBase
  dsimp only at p q
  rw [q]
  simpa only [same, ← Nat.shiftLeft_add,
    show k+(e-(k:Int)-f.targetExponent (totalExponent m e)).toNat =
      (e-f.targetExponent (totalExponent m e)).toNat by omega] using p


/-- A small integer magnitude on the finite binary32 lattice is represented
    exactly in both formats. Narrowing its binary64 normalization restores
    exactly the binary32 normalization (including binary32 subnormals). -/
theorem exact_wide_then_narrow (s : UnpackedFloat.Sign)
    (m : Nat) (e : Int) (hm : 0 < m) (bits : m < 2^24) (lo : -149 ≤ e) :
    let narrow : UnpackedFloat → UnpackedFloat := fun
      | .finite sign mant exp _ => round Format.binary32 sign mant exp
      | v => v
    narrow (round Format.binary64 s m e) = round Format.binary32 s m e := by
  let t32 := Format.binary32.targetExponent (totalExponent m e)
  let t64 := Format.binary64.targetExponent (totalExponent m e)
  have l := (Nat.log2_lt (by omega)).mpr bits
  have fit32 : t32 ≤ e := by
    change max ((m.log2:Int)+1+e-24) (-149) ≤ e
    omega
  have order : t64 ≤ t32 := by
    change max ((m.log2:Int)+1+e-53) (-1074) ≤ max ((m.log2:Int)+1+e-24) (-149)
    omega
  have fit64 : t64 ≤ e := by omega
  have w := exact_round Format.binary64 s m e hm fit64
  have n := exact_round Format.binary32 s m e hm fit32
  dsimp only at w n ⊢
  rw [w,n]
  dsimp only
  let p := (e-t32).toNat
  let k := (t32-t64).toNat
  have composed : p+k = (e-t64).toNat := by omega
  have exponents : t32-(k:Int) = t64 := by omega
  have same := total_padding m p e hm
  have normExp : e-(p:Int) = t32 := by omega
  rw [normExp] at same
  have canonical : Format.binary32.targetExponent (totalExponent (m <<< p) t32) = t32 := by
    change Format.binary32.targetExponent (totalExponent (m <<< p) t32) =
      Format.binary32.targetExponent (totalExponent m e)
    rw [same]
  have padded := padded_round_canonical Format.binary32 s (m <<< p) t32 k
    (Nat.shiftLeft_pos_iff.mpr hm) canonical
  rwa [← Nat.shiftLeft_add, composed, exponents] at padded

#print axioms exact_padding_invariant
#print axioms exact_wide_then_narrow
end Vetch.MixedRound

namespace Vetch.MixedRound
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound

theorem widen_normal_signed (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (log : m.log2=23) (lo : -149 ≤ e) :
    round Format.binary64 s m e =
      .finite s (m <<< 29) (e-29) (Nat.shiftLeft_pos_iff.mpr hm) := by
  have target := normal32_widen_target m e log lo
  have bound : Format.binary64.targetExponent (totalExponent m e) ≤ e := by omega
  have h := exact_round Format.binary64 s m e hm bound
  dsimp only at h
  rwa [target, show (e-(e-29)).toNat=29 by omega] at h

theorem add_aligned_mixed (f : Format) (a b : Nat) (e : Int) (ha : 0<a) (hb : 0<b) :
    add f (.finite .positive a e ha) (.finite .negative b e hb) =
      normalize f ((a:Int)-b) e .positive := by
  simp only [add, Int.min_self, decreaseExponent, Int.sub_self, Int.toNat_zero,
    Nat.shiftLeft_zero, Int.natCast_zero, Sign.apply, Int.sub_eq_add_neg]

theorem norm_pos (f : Format) (a b : Nat) (e : Int) (h : b<a) :
    normalize f ((a:Int)-b) e .positive =
      round f .positive (a-b) e := by
  unfold normalize
  rw [Int.compare_eq_gt.mpr (show (0:Int)<(a:Int)-b by omega)]
  rw [Int.toNat_sub]

theorem norm_neg (f : Format) (a b : Nat) (e : Int) (h : a<b) :
    normalize f ((a:Int)-b) e .positive =
      round f .negative (b-a) e := by
  unfold normalize
  rw [Int.compare_eq_lt.mpr (show (a:Int)-b<(0:Int) by omega)]
  rw [show -((a:Int)-b) = (b:Int)-a by omega, Int.toNat_sub]

def wide : UnpackedFloat → UnpackedFloat
  | .finite s m e _ => round Format.binary64 s m e
  | v => v

def narrow : UnpackedFloat → UnpackedFloat
  | .finite s m e _ => round Format.binary32 s m e
  | v => v

theorem settle_diff (sgn : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (bits : m < 2^24) (lo : -149 ≤ e) :
    narrow (round Format.binary64 sgn (m <<< 29) (e-29)) =
      round Format.binary32 sgn m e := by
  have l := (Nat.log2_lt (by omega)).mpr bits
  have fits : Format.binary64.targetExponent (totalExponent m e) ≤ e-29 := by
    change max ((m.log2:Int)+1+e-53) (-1074) ≤ e-29
    omega
  have invariant := exact_padding_invariant Format.binary64 sgn m 29 e hm fits
  change round Format.binary64 sgn (m <<< 29) (e-29) = round Format.binary64 sgn m e at invariant
  rw [invariant]
  exact exact_wide_then_narrow sgn m e hm bits lo

/-- Exact signed difference for two opposite-sign normal binary32 significands
    with a common lattice exponent. Results may be subnormal or signed finite,
    and equal magnitudes yield the model's positive zero. -/
theorem add_same_binade_mixed
    (a b : Nat) (e : Int) (ha : 0<a) (hb : 0<b)
    (la : a.log2=23) (lb : b.log2=23) (lo : -149 ≤ e) (_hi : e ≤ 104) :
    let x : UnpackedFloat := .finite .positive a e ha
    let y : UnpackedFloat := .finite .negative b e hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  have ba := (Nat.log2_eq_iff (by omega : a ≠ 0)).mp la
  have bb := (Nat.log2_eq_iff (by omega : b ≠ 0)).mp lb
  dsimp only [wide]
  rw [widen_normal_signed .positive a e ha la lo, widen_normal_signed .negative b e hb lb lo]
  rw [add_aligned_mixed, add_aligned_mixed]
  rcases Nat.lt_trichotomy a b with h|h|h
  · have padOrder : a <<< 29 < b <<< 29 := by simp only [Nat.shiftLeft_eq]; omega
    have difference : (b <<< 29)-(a <<< 29) = (b-a) <<< 29 := by
      simp only [Nat.shiftLeft_eq]
      omega
    rw [norm_neg _ _ _ _ padOrder, norm_neg _ _ _ _ h, difference]
    exact settle_diff .negative (b-a) e (by omega) (by omega) lo
  · subst b
    simp [normalize, narrow]
  · have padOrder : b <<< 29 < a <<< 29 := by simp only [Nat.shiftLeft_eq]; omega
    have difference : (a <<< 29)-(b <<< 29) = (a-b) <<< 29 := by
      simp only [Nat.shiftLeft_eq]
      omega
    rw [norm_pos _ _ _ _ padOrder, norm_pos _ _ _ _ h, difference]
    exact settle_diff .positive (a-b) e (by omega) (by omega) lo

theorem add_same_binade_equal_pos_zero
    (a : Nat) (e : Int) (ha : 0<a) (la : a.log2=23) (lo : -149 ≤ e) (hi : e ≤ 104) :
    let x : UnpackedFloat := .finite .positive a e ha
    let y : UnpackedFloat := .finite .negative a e ha
    narrow (add Format.binary64 (wide x) (wide y)) = .zero .positive := by
  dsimp only
  rw [add_same_binade_mixed a a e ha ha la la lo hi, add_aligned_mixed]
  simp [normalize]

#print axioms add_same_binade_mixed
#print axioms add_same_binade_equal_pos_zero
end Vetch.MixedRound
