import LargeGap

namespace Vetch.NormalNeighbour
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open Vetch.ExactRound Vetch.LargeGap

/-- Strict quarter of the upper-binade ULP is inside the binary32
rounding neighbourhood of a normal value on both sides. Work on an
integer lattice with k+2 steps of scale difference and e+k+1 >= -149.
The lower-binade path explicitly handles the asymmetric power-of-two
case by choosing a smaller pre-round scale and rescaling the carry. -/
theorem stable_f32 (s : UnpackedFloat.Sign) (m c k : Nat) (e : Int)
    (hc : c.log2=23) (hp : 0<c) (exp : -149 ≤ e+(k+1:Nat))
    (above : c*2^(k+2) < m+2^k)
    (below : m < c*2^(k+2)+2^k) :
    round Format.binary32 s m e = .finite s c (e+(k+2:Nat)) hp := by
  let p := 2^k
  have ppos : 0<p := Nat.two_pow_pos _
  have two : 2^(k+1)=2*p := by rw [Nat.pow_succ, Nat.mul_comm]
  have four : 2^(k+2)=4*p := by rw [show k+2=k+1+1 by omega, Nat.pow_succ, two]; omega
  have cb := (Nat.log2_eq_iff (by omega)).mp hc
  have lowPower : 2^(22+(k+2))=2^22*(4*p) := by rw [Nat.pow_add, four]
  have threshold : 2^(23+(k+2))=2^23*(4*p) := by rw [Nat.pow_add, four]
  have upperPower : 2^(24+(k+2))=2^24*(4*p) := by rw [Nat.pow_add, four]
  rw [four] at above below
  have lower := Nat.mul_le_mul_right (4*p) cb.1
  have upper := Nat.mul_le_mul_right (4*p) (show c≤2^24-1 by omega)
  have ml : 2^(22+(k+2))≤m := by rw [lowPower]; omega
  have mu : m<2^(24+(k+2)) := by rw [upperPower]; omega
  have mp : 0<m := by have := Nat.two_pow_pos (22+(k+2)); omega
  by_cases next : 2^(23+(k+2))≤m
  · have lg : m.log2=23+(k+2) := (Nat.log2_eq_iff (by omega)).mpr
      ⟨next, by simpa only [show 23+(k+2)+1=24+(k+2) by omega] using mu⟩
    have target : Format.binary32.targetExponent (totalExponent m e) = e+((k+1)+1:Nat) := by
      change max ((m.log2:Int)+1+e-24) (-149)=_
      omega
    have near := round_at_strict_center Format.binary32 s m c (k+1) e target
      (by rw [show k+1+1=k+2 by omega, four, two]; omega)
      (by rw [show k+1+1=k+2 by omega, four, two]; omega)
    let t := e+(k+2:Nat)
    have canon := normal32_target c t hc (by omega)
    have final : shiftToTargetExponent Format.binary32 c t .exact =
        (⟨c,false,false⟩,t) := by
      rw [shiftToTargetExponent, canon]
      simp only [shiftToExponent, Int.sub_self, Int.toNat_zero, Int.natCast_zero, Int.add_zero]
      rfl
    dsimp only at near
    rw [show e+((k+1)+1:Nat)=t by omega, final] at near
    simpa only [dite_eq_right (Nat.ne_of_gt hp), t] using near
  · have cmin : c=2^23 := by
      by_cases h : c=2^23
      · exact h
      exfalso
      have atLeast := Nat.mul_le_mul_right (4*p) (show 2^23+1≤c by omega)
      rw [Nat.add_mul, Nat.one_mul] at atLeast
      rw [threshold] at next
      omega
    have lg : m.log2=22+(k+2) := (Nat.log2_eq_iff (by omega)).mpr
      ⟨ml, by simpa only [show 22+(k+2)+1=23+(k+2) by omega] using Nat.lt_of_not_ge next⟩
    let t := e+(k+1:Nat)
    have target : Format.binary32.targetExponent (totalExponent m e)=t := by
      change max ((m.log2:Int)+1+e-24) (-149)=_
      omega
    have near := round_at_strict_center Format.binary32 s m (2*c) k e target
      (by rw [two]; simpa only [Nat.mul_comm 2 c, Nat.mul_assoc, show (2:Nat)*(2*p)=4*p by omega] using above)
      (by rw [two]; simpa only [Nat.mul_comm 2 c, Nat.mul_assoc, show (2:Nat)*(2*p)=4*p by omega] using below)
    have carry : Format.binary32.targetExponent (totalExponent (2*c) t)=t+1 := by
      rw [cmin, show (2:Nat)*2^23=2^24 by decide, totalExponent, Nat.log2_two_pow]
      change max (24+1+t-24) (-149)=_
      omega
    have final : shiftToTargetExponent Format.binary32 (2*c) t .exact =
        (⟨c,false,false⟩,t+1) := by
      rw [shiftToTargetExponent, carry, cmin]
      have step : ((t+1)-t).toNat=1 := by omega
      simp only [shiftToExponent, step, Int.natCast_one]
      rfl
    dsimp only at near
    change round Format.binary32 s m e =
      if h : (shiftToTargetExponent Format.binary32 (2*c) t .exact).1.mantissa=0 then .zero s
      else .finite s (shiftToTargetExponent Format.binary32 (2*c) t .exact).1.mantissa
        (shiftToTargetExponent Format.binary32 (2*c) t .exact).2 (Nat.pos_of_ne_zero h) at near
    rw [final] at near
    simpa only [dite_eq_right (Nat.ne_of_gt hp), show t+1=e+(k+2:Nat) by omega] using near

#print axioms stable_f32
end Vetch.NormalNeighbour
