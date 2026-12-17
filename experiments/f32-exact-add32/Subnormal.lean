import LargeFiniteAdd

namespace Vetch.Subnormal
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding
open Vetch.LargeFiniteAdd

/-- Widening an arbitrary exact nonzero dyadic f32 (including subnormal
significands) simply pads the significand to binary64's target scale. -/
theorem widen24 (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (bits : m<2^24) (lo : -149≤e) :
    let k := (52-m.log2)
    round Format.binary64 s m e =
      .finite s (m <<< k) (e-k) (Nat.shiftLeft_pos_iff.mpr hm) := by
  let k := 52-m.log2
  have hLog := (Nat.log2_lt (by omega)).mpr bits
  have target : Format.binary64.targetExponent (totalExponent m e)=e-(k:Int) := by
    change max ((m.log2:Int)+1+e-53) (-1074)=e-(k:Int)
    dsimp [k]
    omega
  have fits : Format.binary64.targetExponent (totalExponent m e)≤e := by omega
  have h := exact_round Format.binary64 s m e hm fits
  dsimp only at h ⊢
  rwa [target, show (e-(e-(k:Int))).toNat=k by omega] at h

theorem normalize64_scale (n e : Int) (k : Nat) :
    normalize Format.binary64 (n*((2^k:Nat):Int)) (e-k) .positive =
      normalize Format.binary64 n e .positive := by
  have kp : 0<((2^k:Nat):Int) := by exact_mod_cast Nat.two_pow_pos k
  by_cases zero : n=0
  · simp [normalize, zero]
  · by_cases positive : 0<n
    · have pscaled := Int.mul_pos positive kp
      rw [normalize, normalize, Int.compare_eq_gt.mpr positive, Int.compare_eq_gt.mpr pscaled]
      have equiv : (n*((2^k:Nat):Int)).toNat=n.toNat<<<k := by
        rw [Int.toNat_mul (by omega) (by omega), Nat.shiftLeft_eq, Int.toNat_natCast]
      rw [equiv]
      exact round_padding Format.binary64 .positive n.toNat k e (by omega)
    · have negative : n<0 := by omega
      have nscaled := Int.mul_neg_of_neg_of_pos negative kp
      rw [normalize, normalize, Int.compare_eq_lt.mpr negative, Int.compare_eq_lt.mpr nscaled]
      have equiv : (-(n*((2^k:Nat):Int))).toNat=(-n).toNat<<<k := by
        rw [← Int.neg_mul, Int.toNat_mul (by omega) (by omega), Nat.shiftLeft_eq, Int.toNat_natCast]
      rw [equiv]
      exact round_padding Format.binary64 .negative (-n).toNat k e (by omega)

theorem align_any (f : Format) (s t : UnpackedFloat.Sign)
    (a b : Nat) (ea eb : Int) (ha : 0<a) (hb : 0<b) :
    let z := min ea eb
    add f (.finite s a ea ha) (.finite t b eb hb) =
      normalize f (s.apply (a<<<(ea-z).toNat : Nat) +
        t.apply (b<<<(eb-z).toNat : Nat)) z .positive := by
  rfl

theorem wide_add24 (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (bb : b<2^24) (lo : -149≤e) :
    add Format.binary64 (wide (.finite s a e ha)) (wide (.finite t b (e+d) hb)) =
      normalize Format.binary64 (aligned s t a b d) e .positive := by
  let ka := 52-a.log2
  let kb := 52-b.log2
  let ea := e-(ka:Int)
  let eb := e+d-(kb:Int)
  let z := min ea eb
  let k := (e-z).toNat
  have za : z≤ea := Int.min_le_left _ _
  have zb : z≤eb := Int.min_le_right _ _
  have zEq : e-(k:Int)=z := by omega
  have aEq : ka+(ea-z).toNat=k := by omega
  have bEq : kb+(eb-z).toNat=d+k := by omega
  dsimp only [wide]
  rw [widen24 s a e ha ba lo, widen24 t b (e+d) hb bb (by omega)]
  rw [align_any]
  change normalize Format.binary64 (s.apply ((a<<<ka)<<<(ea-z).toNat : Nat) +
    t.apply ((b<<<kb)<<<(eb-z).toNat : Nat)) z .positive = _
  rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, aEq, bEq, Nat.shiftLeft_add b d k, ← zEq]
  have alignedEq : s.apply (a<<<k : Nat) + t.apply ((b<<<d)<<<k : Nat) =
      aligned s t a b d*((2^k:Nat):Int) := by
    cases s <;> cases t <;> simp only [aligned, Sign.apply, Nat.shiftLeft_eq,
      Int.natCast_mul] <;> rw [Int.add_mul] <;> simp only [Int.neg_mul]
  rw [alignedEq, normalize64_scale]

#print axioms widen24
#print axioms wide_add24
end Vetch.Subnormal

namespace Vetch.Subnormal
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding Vetch.LargeFiniteAdd

theorem add24_gap_le26 (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (bb : b<2^24) (lo : -149≤e) (hd : d≤26) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  dsimp only
  rw [wide_add24 s t a b d e ha hb ba bb lo, align_native Format.binary32]
  obtain ⟨lower,upper⟩ := aligned_bounds s t a b d ba bb hd
  exact normalize64_then_normalize32 _ _ lower upper lo

/-- In the large-gap case the smaller operand may be subnormal. The
larger must be normal, which follows from valid canonical exponents. -/
theorem add24_gap_ge27 (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (lb : b.log2=23) (lo : -149≤e) (hd : 27≤d) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  let center := b*2^d
  let m := dominantMagnitude s t a b d
  have bb := (Nat.log2_eq_iff (by omega : b ≠ 0)).mp lb
  have cap : 2^24≤2^(d-3) := Nat.pow_le_pow_right (by decide) (by omega)
  have tiny : a<2^(d-3) := by omega
  have scale : 2^(d-3)≤2^d := Nat.pow_le_pow_right (by decide) (by omega)
  have unit : 2^d≤center := Nat.le_trans (by simp) (Nat.mul_le_mul_right _ (show 1≤b by omega))
  have dom : a<center := by omega
  have dom' : a≤b<<<d := by rw [Nat.shiftLeft_eq]; omega
  have mPos : 0<m := by
    dsimp [m, dominantMagnitude]
    rw [Nat.shiftLeft_eq]
    change 0<(if s=t then center+a else center-a)
    split <;> omega
  have near : center<m+2^(d-3) ∧ m<center+2^(d-3) := by
    dsimp [m, dominantMagnitude]
    rw [Nat.shiftLeft_eq]
    change center<(if s=t then center+a else center-a)+2^(d-3) ∧
      (if s=t then center+a else center-a)<center+2^(d-3)
    split <;> omega
  dsimp only
  rw [wide_add24 s t a b d e ha hb ba (by omega) lo, align_native Format.binary32]
  rw [aligned_dominant s t a b d dom']
  rw [normalize_sign_magnitude Format.binary64 t m e mPos,
      normalize_sign_magnitude Format.binary32 t m e mPos]
  exact stable_chain t m b d e lb hb hd lo near.1 near.2

/-- Both nonzero finite canonical input classes in one theorem: below
the 24-bit significand width at lattice exponent -149, or at the
normal 24-bit width. Upper exponent 104 excludes infinite inputs. -/
theorem add_finite_ordered (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (bb : b<2^24)
    (lo : -149≤e) (_hi : e+d≤104) (bcase : e+d=-149 ∨ b.log2=23) :
    let x : UnpackedFloat := .finite s a e ha
    let y : UnpackedFloat := .finite t b (e+d) hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  by_cases small : d≤26
  · exact add24_gap_le26 s t a b d e ha hb ba bb lo small
  · rcases bcase with h|h
    · omega
    · exact add24_gap_ge27 s t a b d e ha hb ba h lo (by omega)

theorem add_finite (s t : UnpackedFloat.Sign) (a b : Nat) (ea eb : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (bb : b<2^24)
    (loa : -149≤ea) (hia : ea≤104) (lob : -149≤eb) (hib : eb≤104)
    (acase : ea=-149 ∨ a.log2=23) (bcase : eb=-149 ∨ b.log2=23) :
    let x : UnpackedFloat := .finite s a ea ha
    let y : UnpackedFloat := .finite t b eb hb
    narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  dsimp only
  by_cases order : ea≤eb
  · let d := (eb-ea).toNat
    have diff : ea+(d:Int)=eb := by omega
    have h := add_finite_ordered s t a b d ea ha hb ba bb loa (by omega)
      (by rwa [diff])
    dsimp only at h
    simpa only [diff] using h
  · let d := (ea-eb).toNat
    have diff : eb+(d:Int)=ea := by omega
    have h := add_finite_ordered t s b a d eb hb ha bb ba lob (by omega)
      (by rwa [diff])
    dsimp only at h
    rw [diff] at h
    rw [finite_add_comm Format.binary32 s t a b ea eb ha hb, ← h]
    dsimp only [wide]
    rw [widen24 s a ea ha ba loa, widen24 t b eb hb bb lob]
    rw [finite_add_comm Format.binary64 s t]

theorem subnormal_cancel (a : Nat) (ha : 0<a) (ba : a<2^23) :
    let x : UnpackedFloat := .finite .positive a (-149) ha
    let y : UnpackedFloat := .finite .negative a (-149) ha
    narrow (add Format.binary64 (wide x) (wide y)) = .zero .positive := by
  dsimp only
  rw [add_finite .positive .negative a a (-149) (-149) ha ha
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl rfl) (Or.inl rfl), add_aligned_mixed]
  simp [normalize]

#print axioms add24_gap_le26
#print axioms add24_gap_ge27
#print axioms add_finite
#print axioms subnormal_cancel
end Vetch.Subnormal
