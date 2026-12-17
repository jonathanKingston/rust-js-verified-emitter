import Subnormal

namespace Vetch.PackedBoundary
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound

def Canonical32 : UnpackedFloat → Prop
  | .finite _ m e _ => m<2^24 ∧ -149≤e ∧ e≤104 ∧ (e = -149 ∨ m.log2=23)
  | _ => True

theorem unpack_f32_canonical (f : Float32.Model) : Canonical32 f.unpack := by
  unfold Float32.Model.unpack unpack
  dsimp only
  split
  next =>
    split <;> trivial
  next notMax =>
    split
    next isZero =>
      split
      next => trivial
      next =>
        simp only [Canonical32]
        rw [isZero]
        simp only [BitVec.toNat_zero, Int.natCast_zero]
        have h := (unpackMantissa (spec:=Format.binary32) f.toBits.toBitVec).isLt
        change _ < 2^23 at h
        change (unpackMantissa (spec:=Format.binary32) f.toBits.toBitVec).toNat < 2^24 ∧
          -149 ≤ -150+1 ∧ -150+1 ≤ 104 ∧ (-150+1 = -149 ∨ _)
        omega
    next nnz =>
      let exponent := unpackExponent (spec:=Format.binary32) f.toBits.toBitVec
      let fraction := unpackMantissa (spec:=Format.binary32) f.toBits.toBitVec
      have ehi : exponent.toNat < 255 := by
        have h := exponent.isLt
        change exponent.toNat<256 at h
        have neq : exponent.toNat≠255 := by
          intro eq
          apply notMax
          apply BitVec.eq_of_toNat_eq
          exact eq
        omega
      have elo : 0<exponent.toNat := by
        exact BitVec.toNat_pos_of_ne_zero nnz
      have fh := fraction.isLt
      change fraction.toNat<2^23 at fh
      have mm : (1#1 ++ fraction).toNat=2^23+fraction.toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt fh, Nat.shiftLeft_eq]
        simp
      change (1#1++fraction).toNat<2^24 ∧ -149≤(exponent.toNat:Int)-150 ∧
        (exponent.toNat:Int)-150≤104 ∧
        ((exponent.toNat:Int)-150 = -149 ∨ (1#1++fraction).toNat.log2=23)
      rw [mm]
      have lg : (2^23+fraction.toNat).log2=23 :=
        (Nat.log2_eq_iff (by omega)).mpr ⟨by omega,by omega⟩
      omega

/-- Exact actual pack branch: a finite unpacked f32 result with exponent
above 104 becomes the signed packed infinity, not a numerically saturated
finite value. -/
theorem pack32_overflow (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (over : 105≤e) :
    Float32.Model.pack (.finite s m e hm) =
      Float32.Model.pack (.infinity s) := by
  have cond : 2^Format.binary32.exponentBits ≤
      (e + Format.binary32.exponentBias + Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 := by
    change 256 ≤ (e+127+23).toNat+1
    omega
  unfold Float32.Model.pack
  simp only [pack, ite_eq_left cond]

#print axioms unpack_f32_canonical
#print axioms pack32_overflow
end Vetch.PackedBoundary

namespace Vetch.PackedBoundary
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

@[simp] theorem unpack_sign_components {f : Format} {s e m} :
    unpackSign (packComponents f s e m) = s.toBitVec := by
  ext i hi
  have ix : i=0 := by omega
  subst i
  simp [unpackSign, packComponents, BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi]
  simp [BitVec.getElem_append]

theorem unpack_pack64_normal (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (log : m.log2=52) (low : -1074≤e) (high : e≤971) :
    (Float.Model.pack (.finite s m e hm)).unpack = .finite s m e hm := by
  let exp := (e+1075).toNat
  have ep : 0<exp := by omega
  have el : exp<2047 := by omega
  have enc : (e+Format.binary64.exponentBias+Format.binary64.mantissaBitsWithoutImplicit).toNat=exp := by
    change (e+1023+52).toNat=_
    omega
  have no : ¬2^Format.binary64.exponentBits≤exp+1 := by
    change ¬2048≤exp+1
    omega
  have normalized : m.log2+1=Format.binary64.mantissaBits := by change m.log2+1=53; rw [log]
  have modExp : (BitVec.ofNat 11 exp).toNat=exp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  have modMant : (BitVec.ofNat 52 m).toNat=m-2^52 := by
    rw [BitVec.toNat_ofNat]
    have bound := (Nat.log2_eq_iff (by omega : m≠0)).mp log
    have hlow : 2^52≤m := bound.1
    rw [Nat.mod_eq_sub_mod hlow, Nat.mod_eq_of_lt]
    omega
  have enotMax : (BitVec.ofNat 11 exp) ≠ -1#11 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [modExp] at this
    change exp=2047 at this
    omega
  have enotZero : (BitVec.ofNat 11 exp) ≠ 0#11 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [modExp] at this
    change exp=0 at this
    omega
  have sig : Sign.ofBitVec s.toBitVec=s := by cases s <;> rfl
  have implied : (1#1 ++ BitVec.ofNat 52 m).toNat=m := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 52 m).isLt,
      Nat.shiftLeft_eq, modMant]
    have bound := (Nat.log2_eq_iff (by omega : m≠0)).mp log
    simp
    omega
  have ex : (exp:Int)-1075=e := by omega
  unfold Float.Model.unpack Float.Model.pack
  dsimp only
  simp only [pack, enc, ite_eq_right no, ite_eq_left normalized,
    unpack, unpackMantissa_packComponents, unpackExponent_packComponents,
    unpack_sign_components, enotMax, enotZero, ite_false, sig, implied, modExp]
  change UnpackedFloat.finite s m ((exp:Int)-1075) _ = _
  rw [ex]

#print axioms unpack_pack64_normal
end Vetch.PackedBoundary
