import PackedBoundary

namespace Vetch.Round64Boundary
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.PackedBoundary Vetch.LargeGap

theorem unpack_pack64_zero (s : UnpackedFloat.Sign) :
    (Float.Model.pack (.zero s)).unpack = .zero s := by cases s <;> rfl

theorem unpack_pack64_inf (s : UnpackedFloat.Sign) :
    (Float.Model.pack (.infinity s)).unpack = .infinity s := by cases s <;> rfl

theorem unpack_pack64_nan :
    (Float.Model.pack .notANumber).unpack = .notANumber := by rfl

/-- All nonzero binary32-derived dyadics used for input widening and
exact sums are normal and finite in binary64. This checks the output
of the actual IEEE round computation, including a significand carry. -/
theorem round64_normal (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (low : -149≤e) (high : e+(m.log2:Int)≤128) :
    ∃ (mant : Nat) (ex : Int) (pos : 0<mant),
      round Format.binary64 s m e = .finite s mant ex pos ∧
      mant.log2=52 ∧ -1074≤ex ∧ ex≤971 := by
  let t := e+(m.log2:Int)-52
  have target : Format.binary64.targetExponent (totalExponent m e)=t := by
    change max ((m.log2:Int)+1+e-53) (-1074)=t
    dsimp [t]
    omega
  have tlo : -1074≤t := by dsimp [t]; omega
  have thi : t≤76 := by dsimp [t]; omega
  by_cases exactFits : t≤e
  · let k := (e-t).toNat
    have eqK : (k:Int)=e-t := by omega
    have h := exact_round Format.binary64 s m e hm (by rw [target]; exact exactFits)
    dsimp only at h
    rw [target] at h
    refine ⟨m<<<k,t,Nat.shiftLeft_pos_iff.mpr hm,h,?_,tlo,by omega⟩
    rw [log_shift m k hm]
    dsimp [t] at eqK
    omega
  · let k := (t-e).toNat-1
    have eqK : (k+1:Nat) = (t-e).toNat := by dsimp [k]; omega
    have tk : e+(k+1:Nat)=t := by omega
    have power : 0<(2:Nat)^(k+1) := Nat.two_pow_pos _
    have rawLo := (Nat.le_log2 (by omega : m≠0)).mp (Nat.le_refl m.log2)
    have rawHi := (Nat.log2_lt (by omega : m≠0)).mp (show m.log2<m.log2+1 by omega)
    have qlo : 2^52≤m/2^(k+1) := by
      apply (Nat.le_div_iff_mul_le power).mpr
      rwa [← Nat.pow_add, show 52+(k+1)=m.log2 by dsimp [t] at tk; omega]
    have qhi : m/2^(k+1)<2^53 := by
      apply (Nat.div_lt_iff_lt_mul power).mpr
      rwa [← Nat.pow_add, show 53+(k+1)=m.log2+1 by dsimp [t] at tk; omega]
    let r := ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1)).roundedMantissa
    obtain ⟨lower,upper⟩ := rounded_bounds m k
    change m/2^(k+1)≤r at lower
    change r≤m/2^(k+1)+1 at upper
    have rlo : 2^52≤r := by omega
    have rhi : r≤2^53 := by omega
    have rh : 0<r := by omega
    have neg : (e-t).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    have first : shiftToTargetExponent Format.binary64 m e .exact =
        ((ExtendedMantissa.ofMantissaAndAccuracy m .exact) >>> (k+1),t) := by
      rw [shiftToTargetExponent,target]
      simp only [shiftToExponent, ← eqK, tk]
    have staged : round Format.binary64 s m e = roundWithAccuracy Format.binary64 s m e .exact := by
      unfold round
      rw [target]
      change roundWithAccuracy Format.binary64 s (m<<<(e-t).toNat) (e-(e-t).toNat) .exact=_
      simp only [neg, Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero]
    by_cases carry : r=2^53
    · have targetFinal : Format.binary64.targetExponent (totalExponent r t)=t+1 := by
        rw [carry,totalExponent,Nat.log2_two_pow]
        change max (53+1+t-53) (-1074)=t+1
        omega
      have final : shiftToTargetExponent Format.binary64 r t .exact =
          (⟨2^52,false,false⟩,t+1) := by
        rw [shiftToTargetExponent,targetFinal,carry]
        have ss : ((t+1)-t).toNat=1 := by omega
        simp only [shiftToExponent,ss,Int.natCast_one]
        rfl
      refine ⟨2^52,t+1,by decide,?_,Nat.log2_two_pow,by omega,by omega⟩
      rw [staged]
      unfold roundWithAccuracy
      rw [first]
      change (let (z, ze) := shiftToTargetExponent Format.binary64 r t .exact
        if h : z.mantissa=0 then UnpackedFloat.zero s
        else UnpackedFloat.finite s z.mantissa ze (Nat.pos_of_ne_zero h)) = _
      rw [final]
      simp only [dite_eq_right (by decide : (2^52:Nat)≠0)]
    · have lg : r.log2=52 := (Nat.log2_eq_iff (by omega)).mpr ⟨rlo,by omega⟩
      have targetFinal : Format.binary64.targetExponent (totalExponent r t)=t := by
        change max ((r.log2:Int)+1+t-53) (-1074)=t
        omega
      have final : shiftToTargetExponent Format.binary64 r t .exact =
          (⟨r,false,false⟩,t) := by
        rw [shiftToTargetExponent,targetFinal]
        simp only [shiftToExponent,Int.sub_self,Int.toNat_zero,Int.natCast_zero,Int.add_zero]
        rfl
      refine ⟨r,t,rh,?_,lg,tlo,by omega⟩
      rw [staged]
      unfold roundWithAccuracy
      rw [first]
      change (let (z, ze) := shiftToTargetExponent Format.binary64 r t .exact
        if h : z.mantissa=0 then UnpackedFloat.zero s
        else UnpackedFloat.finite s z.mantissa ze (Nat.pos_of_ne_zero h)) = _
      rw [final]
      simp only [dite_eq_right (Nat.ne_of_gt rh)]

theorem round64_pack_roundtrip (s : UnpackedFloat.Sign) (m : Nat) (e : Int)
    (hm : 0<m) (low : -149≤e) (high : e+(m.log2:Int)≤128) :
    (Float.Model.pack (round Format.binary64 s m e)).unpack = round Format.binary64 s m e := by
  obtain ⟨mant,ex,pos,h,lg,lo,hi⟩ := round64_normal s m e hm low high
  rw [h, unpack_pack64_normal s mant ex pos lg lo hi]

#print axioms round64_pack_roundtrip
end Vetch.Round64Boundary
