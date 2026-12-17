import NormalNeighbour

namespace Vetch.LargeFiniteAdd
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding Vetch.LargeGap
open Vetch.NormalNeighbour

theorem normalize64_scale_any (n e : Int) :
    normalize Format.binary64 (n*(2^29:Int)) (e-29) .positive =
      normalize Format.binary64 n e .positive := by
  by_cases zero : n=0
  · simp [normalize, zero]
  · by_cases positive : 0<n
    · have pscaled : 0<n*(2^29:Int) := by omega
      rw [normalize, normalize, Int.compare_eq_gt.mpr positive, Int.compare_eq_gt.mpr pscaled]
      have equiv : (n*(2^29:Int)).toNat=n.toNat<<<29 := by
        rw [Int.toNat_mul (by omega) (by decide), Nat.shiftLeft_eq]
        rfl
      rw [equiv]
      exact round_padding Format.binary64 .positive n.toNat 29 e (by omega)
    · have negative : n<0 := by omega
      have nscaled : n*(2^29:Int)<0 := by omega
      rw [normalize, normalize, Int.compare_eq_lt.mpr negative, Int.compare_eq_lt.mpr nscaled]
      have equiv : (-(n*(2^29:Int))).toNat=(-n).toNat<<<29 := by
        rw [← Int.neg_mul, Int.toNat_mul (by omega) (by decide), Nat.shiftLeft_eq]
        rfl
      rw [equiv]
      exact round_padding Format.binary64 .negative (-n).toNat 29 e (by omega)

theorem widened_normalize (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23) (lo : -149≤e) :
    add Format.binary64 (wide (.finite s a e ha)) (wide (.finite t b (e+d) hb)) =
      normalize Format.binary64 (aligned s t a b d) e .positive := by
  dsimp only [wide]
  rw [widen_normal_signed s a e ha la lo, widen_normal_signed t b (e+d) hb lb (by omega)]
  rw [show (e+(d:Int))-29=(e-29)+(d:Int) by omega, align_native, scale_aligned]
  exact normalize64_scale_any _ _

/-- Near a 24-bit dominant center at scale e+d, the binary64 binade has
logarithm between d+22 and d+23 even at the predecessor boundary. -/
theorem neighbor_log (m c d : Nat) (hc : c.log2=23) (hp : 0<c) (hd : 3≤d)
    (above : c*2^d < m+2^(d-3)) (below : m<c*2^d+2^(d-3)) :
    0<m ∧ d+22≤m.log2 ∧ m.log2≤d+23 := by
  let p := 2^(d-3)
  have ppos : 0<p := Nat.two_pow_pos _
  have eight : 2^d=8*p := by
    rw [show d=(d-3)+3 by omega, Nat.pow_add]
    -- avoid rewriting the local occurrence of d in p
    change 2^(d-3)*2^3 = 8*p
    omega
  have cb := (Nat.log2_eq_iff (by omega)).mp hc
  have lowPower : 2^(d+22)=2^22*(8*p) := by rw [Nat.pow_add, eight, Nat.mul_comm]
  have highPower : 2^(d+24)=2^24*(8*p) := by rw [Nat.pow_add, eight, Nat.mul_comm]
  have lower := Nat.mul_le_mul_right (8*p) cb.1
  have upper := Nat.mul_le_mul_right (8*p) (show c≤2^24-1 by omega)
  rw [eight] at above below
  have ml : 2^(d+22)≤m := by rw [lowPower]; omega
  have mu : m<2^(d+24) := by rw [highPower]; omega
  have mp : 0<m := by have := Nat.two_pow_pos (d+22); omega
  refine ⟨mp,(Nat.le_log2 (by omega)).mpr ml,?_⟩
  have h := (Nat.log2_lt (by omega)).mpr mu
  omega

#print axioms widened_normalize
#print axioms neighbor_log
end Vetch.LargeFiniteAdd

namespace Vetch.LargeFiniteAdd
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.RoundPadding Vetch.LargeGap Vetch.NormalNeighbour

theorem stable_chain (s : UnpackedFloat.Sign) (m c d : Nat) (e : Int)
    (lc : c.log2=23) (hc : 0<c) (hd : 27≤d) (lo : -149≤e)
    (above : c*2^d < m+2^(d-3)) (below : m<c*2^d+2^(d-3)) :
    narrow (round Format.binary64 s m e) = round Format.binary32 s m e := by
  obtain ⟨mp, lowlog, highlog⟩ := neighbor_log m c d lc hc (by omega) above below
  let q := d-2
  have scale : q+2=d := by omega
  have pos : -149 ≤ e+(q+1:Nat) := by omega
  have margin : 2^(d-2)=2^(d-3)*2 := by
    rw [show d-2=(d-3)+1 by omega, Nat.pow_succ]
  have direct := stable_f32 s m c q e lc hc pos
    (by rw [scale]; change c*2^d<m+2^(d-2); omega)
    (by rw [scale]; change m<c*2^d+2^(d-2); omega)
  by_cases exact64 : m.log2≤52
  · have fits : Format.binary64.targetExponent (totalExponent m e) ≤ e := by
      change max ((m.log2:Int)+1+e-53) (-1074) ≤ e
      omega
    let t := Format.binary64.targetExponent (totalExponent m e)
    let k := (e-t).toNat
    have ex : e-(k:Int)=t := by omega
    have w := exact_round Format.binary64 s m e mp fits
    dsimp only at w
    rw [w]
    change round Format.binary32 s (m <<< k) t = _
    rw [← ex]
    exact round_padding Format.binary32 s m k e mp
  · let k := m.log2-53
    have width : k+1+52=m.log2 := by omega
    have target : Format.binary64.targetExponent (totalExponent m e)=e+(k+1:Nat) := by
      change max ((m.log2:Int)+1+e-53) (-1074)=_
      omega
    have powPos : 0 < 2^(k+1) := Nat.two_pow_pos _
    have rawLo := (Nat.le_log2 (by omega : m ≠ 0)).mp (Nat.le_refl m.log2)
    have rawHi := (Nat.log2_lt (by omega : m ≠ 0)).mp (show m.log2<m.log2+1 by omega)
    have qlo : 2^52≤m/2^(k+1) := by
      apply (Nat.le_div_iff_mul_le powPos).mpr
      rwa [← Nat.pow_add, show 52+(k+1)=m.log2 by omega]
    have qhi : m/2^(k+1)<2^53 := by
      apply (Nat.div_lt_iff_lt_mul powPos).mpr
      rwa [← Nat.pow_add, show 53+(k+1)=m.log2+1 by omega]
    obtain ⟨mant,j,mhp,w,errLo,errHi,_⟩ :=
      binary64_error_normal s m k e (by omega) target qlo qhi
    have errorLE : 2^k ≤ 2^(d-3) := Nat.pow_le_pow_right (by decide) (by omega)
    have newAbove : c*2^d < (mant <<< j)+2^(d-2) := by
      rw [Nat.shiftLeft_eq]
      omega
    have newBelow : (mant <<< j) < c*2^d+2^(d-2) := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [w]
    change round Format.binary32 s mant (e+(j:Int)) = _
    have sft := round_padding Format.binary32 s mant j (e+(j:Int)) mhp
    rw [show e+(j:Int)-(j:Int)=e by omega] at sft
    rw [← sft]
    exact (stable_f32 s (mant <<< j) c q e lc hc pos
      (by rw [scale]; exact newAbove) (by rw [scale]; exact newBelow)).trans direct.symm

#print axioms stable_chain
end Vetch.LargeFiniteAdd

namespace Vetch.LargeFiniteAdd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding

def dominantMagnitude (s t : UnpackedFloat.Sign) (a b d : Nat) : Nat :=
  if s=t then (b<<<d)+a else (b<<<d)-a

theorem aligned_dominant (s t : UnpackedFloat.Sign) (a b d : Nat) (h : a≤b<<<d) :
    aligned s t a b d = t.apply (dominantMagnitude s t a b d : Int) := by
  cases s <;> cases t <;> simp [aligned, dominantMagnitude, Sign.apply, Int.ofNat_sub h] <;> omega

theorem normalize_sign_magnitude (f : Format) (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hp : 0<m) :
    normalize f (s.apply (m:Int)) e .positive = round f s m e := by
  cases s with
  | positive =>
    simp only [normalize, Sign.apply]
    rw [Int.compare_eq_gt.mpr (show (0:Int)<(m:Int) by omega), Int.toNat_natCast]
  | negative =>
    simp only [normalize, Sign.apply]
    rw [Int.compare_eq_lt.mpr (show -(m:Int)<(0:Int) by omega), Int.neg_neg, Int.toNat_natCast]

/-- Both signs, ordered finite normal inputs, exponent gap at least 27.
Everything uses Lean's unpacked IEEE model for the actual add and rounds. -/
theorem add_gap_ge27 (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23)
    (lo : -149≤e) (hd : 27≤d) (_hi : e+d≤104) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  let center := b*2^d
  let m := dominantMagnitude s t a b d
  have ba := (Nat.log2_eq_iff (by omega : a ≠ 0)).mp la
  have cap : 2^24≤2^(d-3) := Nat.pow_le_pow_right (by decide) (by omega)
  have tiny : a<2^(d-3) := by omega
  have scale : 2^(d-3) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  have unit : 2^d≤center := by
    exact Nat.le_trans (by simp) (Nat.mul_le_mul_right _ (show 1≤b by omega))
  have dom : a<center := by omega
  have dom' : a≤b<<<d := by rw [Nat.shiftLeft_eq]; omega
  have mPos : 0<m := by
    dsimp [m, dominantMagnitude]
    rw [Nat.shiftLeft_eq]
    change 0 < (if s=t then center+a else center-a)
    split <;> omega
  have near : center<m+2^(d-3) ∧ m<center+2^(d-3) := by
    dsimp [m, dominantMagnitude]
    rw [Nat.shiftLeft_eq]
    change center<(if s=t then center+a else center-a)+2^(d-3) ∧
      (if s=t then center+a else center-a)<center+2^(d-3)
    split <;> omega
  dsimp only
  rw [widened_normalize s t a b d e ha hb la lb lo, align_native Format.binary32]
  rw [aligned_dominant s t a b d dom']
  rw [normalize_sign_magnitude Format.binary64 t m e mPos,
      normalize_sign_magnitude Format.binary32 t m e mPos]
  exact stable_chain t m b d e lb hb hd lo near.1 near.2

/-- Complete *ordered* finite-normal input class: both signs, all exponent
gaps, exact unpacked addition and rounding. Uses the existing small-gap
proof, and the midpoint/error proof when 27≤d. It does not claim packed
overflow encoding or ECMAScript refinement. -/
theorem add_normal_finite_ordered (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23)
    (lo : -149≤e) (hi : e+d≤104) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  by_cases small : d≤26
  · exact add_gap_le26 s t a b d e ha hb la lb lo small hi
  · exact add_gap_ge27 s t a b d e ha hb la lb lo (by omega) hi

#print axioms add_gap_ge27
#print axioms add_normal_finite_ordered
end Vetch.LargeFiniteAdd

namespace Vetch.LargeFiniteAdd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open Vetch.MixedRound

theorem finite_add_comm (f : Format) (s t : UnpackedFloat.Sign) (a b : Nat)
    (ea eb : Int) (ha : 0<a) (hb : 0<b) :
    add f (.finite s a ea ha) (.finite t b eb hb) =
      add f (.finite t b eb hb) (.finite s a ea ha) := by
  simp only [add]
  rw [show min eb ea = min ea eb by omega]
  rw [Int.add_comm]

/-- Either argument order, all finite normal input exponents, either sign.
Equality is between unpacked IEEE model results. -/
theorem add_normal_finite (s t : UnpackedFloat.Sign) (a b : Nat) (ea eb : Int)
    (ha : 0<a) (hb : 0<b) (la : a.log2=23) (lb : b.log2=23)
    (loa : -149≤ea) (hia : ea≤104) (lob : -149≤eb) (hib : eb≤104) :
    let x : UnpackedFloat := .finite s a ea ha
    let y : UnpackedFloat := .finite t b eb hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  dsimp only
  by_cases order : ea≤eb
  · let d := (eb-ea).toNat
    have diff : ea+(d:Int)=eb := by omega
    have h := add_normal_finite_ordered s t a b d ea ha hb la lb loa (by omega)
    dsimp only at h
    simpa only [diff] using h
  · let d := (ea-eb).toNat
    have diff : eb+(d:Int)=ea := by omega
    have h := add_normal_finite_ordered t s b a d eb hb ha lb la lob (by omega)
    dsimp only at h
    rw [diff] at h
    rw [finite_add_comm Format.binary32 s t a b ea eb ha hb, ← h]
    dsimp only [wide]
    rw [widen_normal_signed s a ea ha la loa, widen_normal_signed t b eb hb lb lob]
    rw [finite_add_comm Format.binary64 s t]

#print axioms add_normal_finite
end Vetch.LargeFiniteAdd
