import PackedAdd

namespace Vetch.GuardBoundary
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.PackedBoundary Vetch.PackedAdd Vetch.MixedRound

theorem unpack_pack32_normal (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (log : m.log2=23) (low : -149≤e) (high : e≤104) :
    (Float32.Model.pack (.finite s m e hm)).unpack = .finite s m e hm := by
  let exp := (e+150).toNat
  have ep : 0<exp := by omega
  have el : exp<255 := by omega
  have enc : (e+Format.binary32.exponentBias+Format.binary32.mantissaBitsWithoutImplicit).toNat=exp := by
    change (e+127+23).toNat=_
    omega
  have no : ¬2^Format.binary32.exponentBits≤exp+1 := by
    change ¬256≤exp+1
    omega
  have normalized : m.log2+1=Format.binary32.mantissaBits := by change m.log2+1=24; rw [log]
  have modExp : (BitVec.ofNat 8 exp).toNat=exp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  have modMant : (BitVec.ofNat 23 m).toNat=m-2^23 := by
    rw [BitVec.toNat_ofNat]
    have bound := (Nat.log2_eq_iff (by omega : m≠0)).mp log
    have hlow : 2^23≤m := bound.1
    rw [Nat.mod_eq_sub_mod hlow, Nat.mod_eq_of_lt]
    omega
  have enotMax : (BitVec.ofNat 8 exp) ≠ -1#8 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [modExp] at this
    change exp=255 at this
    omega
  have enotZero : (BitVec.ofNat 8 exp) ≠ 0#8 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [modExp] at this
    change exp=0 at this
    omega
  have sig : Sign.ofBitVec s.toBitVec=s := by cases s <;> rfl
  have implied : (1#1 ++ BitVec.ofNat 23 m).toNat=m := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 23 m).isLt,
      Nat.shiftLeft_eq, modMant]
    have bound := (Nat.log2_eq_iff (by omega : m≠0)).mp log
    simp
    omega
  have ex : (exp:Int)-150=e := by omega
  unfold Float32.Model.unpack Float32.Model.pack
  dsimp only
  simp only [pack, enc, ite_eq_right no, ite_eq_left normalized,
    unpack, unpackMantissa_packComponents, unpackExponent_packComponents,
    unpack_sign_components, enotMax, enotZero, ite_false, sig, implied, modExp]
  change UnpackedFloat.finite s m ((exp:Int)-150) _ = _
  rw [ex]

theorem unpack_pack32_subnormal (s : UnpackedFloat.Sign) (m : Nat)
    (hm : 0<m) (hi : m<2^23) :
    (Float32.Model.pack (.finite s m (-149) hm)).unpack = .finite s m (-149) hm := by
  have hl := (Nat.log2_lt (by omega)).mpr hi
  have small : ¬m.log2+1=Format.binary32.mantissaBits := by
    change ¬m.log2+1=24
    omega
  have mant : (BitVec.ofNat 23 m).toNat=m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have nonzero : BitVec.ofNat 23 m ≠ 0 := by
    intro h
    have h0 := congrArg BitVec.toNat h
    rw [mant] at h0
    change m=0 at h0
    omega
  have sig : Sign.ofBitVec s.toBitVec=s := by cases s <;> rfl
  unfold Float32.Model.unpack Float32.Model.pack
  dsimp only
  simp only [pack, show ¬2^Format.binary32.exponentBits≤((-149:Int)+
    Format.binary32.exponentBias+Format.binary32.mantissaBitsWithoutImplicit).toNat+1 by decide,
    ite_false, ite_eq_right small, unpack, unpackMantissa_packComponents,
    unpackExponent_packComponents, unpack_sign_components, sig, mant, ite_true, eq_self]
  split
  · rename_i h
    exact False.elim ((show (0:BitVec 8)≠ -1 by decide) h)
  · split
    · rename_i h
      exact False.elim (nonzero h)
    · rfl

theorem unpack_pack32_canonical (x : UnpackedFloat) (shape : Canonical32 x) :
    (Float32.Model.pack x).unpack=x := by
  cases x with
  | zero s => cases s <;> rfl
  | infinity s => cases s <;> rfl
  | notANumber => rfl
  | finite s m e hp =>
    obtain ⟨width,lo,hi,casesE⟩ := shape
    by_cases normal : m.log2=23
    · exact unpack_pack32_normal s m e hp normal lo hi
    · have e0 : e = -149 := casesE.resolve_right normal
      subst e
      have msub : m<2^23 := by
        have h := (Nat.log2_lt (by omega)).mpr width
        exact (Nat.log2_lt (by omega)).mp (by omega)
      exact unpack_pack32_subnormal s m hp msub

theorem wide_fround_fixed (a : Float32.Model) :
    widenPacked (narrowPacked (widenPacked a)) = widenPacked a := by
  have valid := unpack_f32_canonical a
  have stable := stable_wide a.unpack valid
  unfold Stable64 at stable
  have roundtrip := narrow_wide_valid a.unpack valid
  unfold widenPacked narrowPacked
  rw [stable,roundtrip,unpack_pack32_canonical a.unpack valid]

#print axioms unpack_pack32_normal
#print axioms unpack_pack32_subnormal
#print axioms wide_fround_fixed
end Vetch.GuardBoundary
