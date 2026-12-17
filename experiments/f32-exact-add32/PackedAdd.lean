import Round64Boundary

namespace Vetch.PackedAdd
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.Gap27 Vetch.RoundPadding
open Vetch.LargeFiniteAdd Vetch.Subnormal Vetch.PackedBoundary Vetch.Round64Boundary

def Stable64 (x : UnpackedFloat) : Prop := (Float.Model.pack x).unpack=x

theorem stable_wide (x : UnpackedFloat) (valid : Canonical32 x) : Stable64 (wide x) := by
  cases x with
  | zero s => exact unpack_pack64_zero s
  | infinity s => exact unpack_pack64_inf s
  | notANumber => exact unpack_pack64_nan
  | finite s m e hp =>
    obtain ⟨width,lo,hi,_⟩ := valid
    have lg := (Nat.log2_lt (by omega)).mpr width
    exact round64_pack_roundtrip s m e hp lo (by omega)

theorem stable_wide_normal (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hp : 0<m) (valid : Canonical32 (.finite s m e hp)) :
    ∃ (a : Nat) (ex : Int) (pos : 0<a), wide (.finite s m e hp)=.finite s a ex pos := by
  obtain ⟨width,lo,hi,_⟩ := valid
  have lg := (Nat.log2_lt (by omega)).mpr width
  obtain ⟨a,ex,pos,h,_,_,_⟩ := round64_normal s m e hp lo (by omega)
  exact ⟨a,ex,pos,h⟩

theorem stable_normalize (n e : Int)
    (lo : -149≤e) (mag : e+(n.natAbs.log2:Int)≤128) :
    Stable64 (normalize Format.binary64 n e .positive) := by
  by_cases zero : n=0
  · simpa [Stable64, normalize,zero] using unpack_pack64_zero .positive
  · by_cases positive : 0<n
    · have hp : 0<n.toNat := by omega
      have absEq : n.natAbs=n.toNat := by omega
      unfold normalize
      rw [Int.compare_eq_gt.mpr positive]
      exact round64_pack_roundtrip .positive n.toNat e hp lo (by simpa only [absEq] using mag)
    · have negative : n<0 := by omega
      have hn : 0<(-n).toNat := by omega
      have absEq : n.natAbs=(-n).toNat := by omega
      unfold normalize
      rw [Int.compare_eq_lt.mpr negative]
      exact round64_pack_roundtrip .negative (-n).toNat e hn lo (by simpa only [absEq] using mag)

theorem aligned_abs_bound (s t : UnpackedFloat.Sign) (a b d : Nat)
    (ba : a<2^24) (bb : b<2^24) :
    (aligned s t a b d).natAbs < 2^(d+25) := by
  have aLo : a≤2^24*2^d-1 := by
    have p : 1≤2^d := Nat.two_pow_pos _
    have h := Nat.mul_le_mul_left (2^24) p
    simpa using (show a≤2^24*2^d-1 by omega)
  have bLo : b*2^d < 2^24*2^d :=
    Nat.mul_lt_mul_of_pos_right bb (Nat.two_pow_pos _)
  have eq : 2^(d+25)=2^24*2^d+2^24*2^d := by
    rw [show d+25=24+d+1 by omega, Nat.pow_succ, Nat.pow_add]
    omega
  rw [eq]
  unfold aligned
  rw [Nat.shiftLeft_eq]
  generalize b*2^d = y at bLo ⊢
  cases s <;> cases t <;> simp only [Sign.apply] <;> omega

theorem stable_add_finite_ordered
    (s t : UnpackedFloat.Sign) (a b d : Nat) (e : Int)
    (ha : 0<a) (hb : 0<b) (ba : a<2^24) (bb : b<2^24) (lo : -149≤e) (hi : e+d≤104) :
    Stable64 (add Format.binary64 (wide (.finite s a e ha)) (wide (.finite t b (e+d) hb))) := by
  rw [wide_add24 s t a b d e ha hb ba bb lo]
  apply stable_normalize _ e lo
  have h := aligned_abs_bound s t a b d ba bb
  by_cases zero : (aligned s t a b d).natAbs=0
  · rw [zero]
    change e+0≤128
    omega
  · have lg := (Nat.log2_lt zero).mpr h
    omega

theorem stable_add_finite
    (s t : UnpackedFloat.Sign) (a b : Nat) (ea eb : Int) (ha : 0<a) (hb : 0<b)
    (va : Canonical32 (.finite s a ea ha)) (vb : Canonical32 (.finite t b eb hb)) :
    Stable64 (add Format.binary64 (wide (.finite s a ea ha)) (wide (.finite t b eb hb))) := by
  have va0 := va
  have vb0 := vb
  obtain ⟨ba,loa,hia,_⟩ := va
  obtain ⟨bb,lob,hib,_⟩ := vb
  by_cases order : ea≤eb
  · let d := (eb-ea).toNat
    have diff : ea+(d:Int)=eb := by omega
    have h := stable_add_finite_ordered s t a b d ea ha hb ba bb loa (by omega)
    simpa only [diff] using h
  · let d := (ea-eb).toNat
    have diff : eb+(d:Int)=ea := by omega
    have h := stable_add_finite_ordered t s b a d eb hb ha bb ba lob (by omega)
    rw [diff] at h
    obtain ⟨x,ex,xp,hx⟩ := stable_wide_normal s a ea ha va0
    obtain ⟨y,ey,yp,hy⟩ := stable_wide_normal t b eb hb vb0
    rw [hx,hy] at h ⊢
    rwa [finite_add_comm Format.binary64 s t]

#print axioms stable_add_finite
end Vetch.PackedAdd

namespace Vetch.PackedAdd
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.MixedRound Vetch.PackedBoundary Vetch.Round64Boundary

theorem narrow_wide_valid (x : UnpackedFloat) (valid : Canonical32 x) :
    narrow (wide x)=x := by
  cases x with
  | zero s => rfl
  | infinity s => rfl
  | notANumber => rfl
  | finite s m e hp =>
    obtain ⟨width,lo,hi,shape⟩ := valid
    have canonical : Format.binary32.targetExponent (totalExponent m e)=e := by
      change max ((m.log2:Int)+1+e-24) (-149)=e
      have l := (Nat.log2_lt (by omega)).mpr width
      rcases shape with h|h <;> omega
    have eq := exact_round Format.binary32 s m e hp (by rw [canonical]; exact Int.le_refl _)
    dsimp only at eq
    have result : round Format.binary32 s m e = .finite s m e hp := by
      simpa only [canonical, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero] using eq
    exact (exact_wide_then_narrow s m e hp width lo).trans result

theorem add_classes (x y : UnpackedFloat) (validX : Canonical32 x) (validY : Canonical32 y) :
    Stable64 (add Format.binary64 (wide x) (wide y)) ∧
      narrow (add Format.binary64 (wide x) (wide y)) = add Format.binary32 x y := by
  have nx := narrow_wide_valid x validX
  have ny := narrow_wide_valid y validY
  have sx := stable_wide x validX
  have sy := stable_wide y validY
  cases x <;> cases y
  case finite.finite s a ea ha t b eb hb =>
    refine ⟨stable_add_finite s t a b ea eb ha hb validX validY,?_⟩
    obtain ⟨ba,loa,hia,ac⟩ := validX
    obtain ⟨bb,lob,hib,bc⟩ := validY
    exact Vetch.Subnormal.add_finite s t a b ea eb ha hb ba bb loa hia lob hib ac bc
  case finite.zero s a ea ha z =>
    obtain ⟨u,ex,p,h⟩ := stable_wide_normal s a ea ha validX
    rw [h] at sx nx ⊢
    exact ⟨sx,nx⟩
  case zero.finite z s a ea ha =>
    obtain ⟨u,ex,p,h⟩ := stable_wide_normal s a ea ha validY
    rw [h] at sy ny ⊢
    exact ⟨sy,ny⟩
  case finite.infinity s a ea ha inf =>
    obtain ⟨u,ex,p,h⟩ := stable_wide_normal s a ea ha validX
    rw [h]
    exact ⟨unpack_pack64_inf inf,rfl⟩
  case infinity.finite inf s a ea ha =>
    obtain ⟨u,ex,p,h⟩ := stable_wide_normal s a ea ha validY
    rw [h]
    exact ⟨unpack_pack64_inf inf,rfl⟩
  case finite.notANumber s a ea ha =>
    obtain ⟨u,ex,p,h⟩ := stable_wide_normal s a ea ha validX
    rw [h]
    exact ⟨unpack_pack64_nan,rfl⟩
  case zero.zero s t => cases s <;> cases t <;> exact ⟨rfl,rfl⟩
  case infinity.infinity s t => cases s <;> cases t <;> exact ⟨rfl,rfl⟩
  case zero.infinity z inf => exact ⟨unpack_pack64_inf inf,rfl⟩
  case infinity.zero inf z => exact ⟨unpack_pack64_inf inf,rfl⟩
  all_goals exact ⟨unpack_pack64_nan,rfl⟩

def widenPacked (a : Float32.Model) : Float.Model :=
  Float.Model.pack (wide a.unpack)

def narrowPacked (a : Float.Model) : Float32.Model :=
  Float32.Model.pack (narrow a.unpack)

/-- The full packed binary32/binary64 equation using Lean 4.36's internal
IEEE models, with explicit model casts. The output is precise packed
model equality; NaN model results use canonical pack encoding. This is
not a theorem about opaque runtime Float casts or ECMAScript yet. -/
theorem packed_add (a b : Float32.Model) :
    narrowPacked (Float.Model.add (widenPacked a) (widenPacked b)) =
      Float32.Model.add a b := by
  have va := unpack_f32_canonical a
  have vb := unpack_f32_canonical b
  have wa := stable_wide a.unpack va
  have wb := stable_wide b.unpack vb
  obtain ⟨stable,eq⟩ := add_classes a.unpack b.unpack va vb
  unfold Stable64 at wa wb stable
  unfold narrowPacked widenPacked Float.Model.add Float32.Model.add
  rw [wa,wb,stable,eq]

#print axioms add_classes
#print axioms packed_add
end Vetch.PackedAdd
