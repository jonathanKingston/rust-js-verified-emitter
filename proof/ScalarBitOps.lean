import CoreScalar

/- Remainder, bitwise and shift lowering for u32 and i32 in the default emitter.
   Rust's side is stated on Nat (u32) and on two's-complement BitVec 32 (i32).
   JavaScript's side models the ECMAScript operators on 32-bit patterns: `&`, `|`,
   `^`, `~` and the shifts read their operands through ToInt32/ToUint32 (the same
   32 bits, `BitVec.ofNat`/`BitVec.ofInt`), shift counts are masked to five bits,
   `>>> 0` reads the bits unsigned (`toNat`) and the other operators read them
   signed (`toInt`). This is an abstract model: it does not prove the emitter,
   the printer, Number arithmetic or a JavaScript engine. Native-vs-JS tests in
   tools/bit_ops.mjs supply the execution evidence. -/
namespace ScalarBitOps
open CoreScalar

def limit : Nat := 4294967296

/-! ## u32 remainder, product and quotient helpers -/

/- `$u32_rem`, `$u32_div` and `$u32_mul`. Operands are integers below 2^32,
   so `%` and `Math.floor(a / b)` are exact on Numbers; the product test is
   exact because rounding is monotone and 2^32 - 1 is representable. -/
def remHelper (a b : Nat) : Outcome :=
  if b = 0 then .error .divisionByZero else .ok (a % b)
def divHelper (a b : Nat) : Outcome :=
  if b = 0 then .error .divisionByZero else .ok (a / b)
def mulHelper (a b : Nat) : Outcome :=
  if a * b > 4294967295 then .error .overflow else .ok (a * b)

theorem rem_agrees (a b : Nat) : remHelper a b = remainder a b := rfl
theorem div_agrees (a b : Nat) : divHelper a b = divide a b := rfl
theorem mul_agrees (a b : Nat) : mulHelper a b = mul limit a b := by
  unfold mulHelper mul bounded limit
  split <;> split <;> first | rfl | (exfalso; omega)

/-! ## u32 bitwise operators: `(a op b) >>> 0` -/

def bits (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

theorem bits_exact {n : Nat} (h : n < limit) : (bits n).toNat = n := by
  unfold bits limit at *
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

def jsAnd (a b : Nat) : Nat := (bits a &&& bits b).toNat
def jsOr (a b : Nat) : Nat := (bits a ||| bits b).toNat
def jsXor (a b : Nat) : Nat := (bits a ^^^ bits b).toNat
def jsNot (a : Nat) : Nat := (~~~bits a).toNat

theorem and_agrees {a b : Nat} (ha : a < limit) (hb : b < limit) : jsAnd a b = a &&& b := by
  simp only [jsAnd, BitVec.toNat_and, bits_exact ha, bits_exact hb]
theorem or_agrees {a b : Nat} (ha : a < limit) (hb : b < limit) : jsOr a b = a ||| b := by
  simp only [jsOr, BitVec.toNat_or, bits_exact ha, bits_exact hb]
theorem xor_agrees {a b : Nat} (ha : a < limit) (hb : b < limit) : jsXor a b = a ^^^ b := by
  simp only [jsXor, BitVec.toNat_xor, bits_exact ha, bits_exact hb]
/-- Rust's `!` on u32 is `u32::MAX - a`. -/
theorem not_agrees {a : Nat} (ha : a < limit) : jsNot a = 4294967295 - a := by
  simp only [jsNot, BitVec.toNat_not, bits_exact ha]

theorem bitwise_range (x : BitVec 32) : x.toNat < limit := x.isLt

/-! ## Shifts: `$shift` panics before JavaScript would mask the count -/

/- Rust with overflow checks panics when the amount is at least the bit width;
   a negative i32 amount is a huge unsigned amount, so it panics as well. -/
def shiftGuard (amount : Int) : Except Trap Nat :=
  if 0 ≤ amount ∧ amount ≤ 31 then .ok amount.toNat else .error .overflow

def rustShl (a : Nat) (amount : Int) : Outcome :=
  if 0 ≤ amount ∧ amount < 32 then .ok (a * 2 ^ amount.toNat % limit) else .error .overflow
def rustShr (a : Nat) (amount : Int) : Outcome :=
  if 0 ≤ amount ∧ amount < 32 then .ok (a / 2 ^ amount.toNat) else .error .overflow

/-- JavaScript masks the count to its low five bits (`& 31`). -/
def jsShl (a : Nat) (amount : Int) : Outcome := do
  let s ← shiftGuard amount
  pure (bits a <<< (s % 32)).toNat
def jsShr (a : Nat) (amount : Int) : Outcome := do
  let s ← shiftGuard amount
  pure (bits a >>> (s % 32)).toNat

theorem guarded_mask {amount : Int} {s : Nat} (h : shiftGuard amount = .ok s) : s % 32 = s := by
  unfold shiftGuard at h
  split at h
  · cases h; omega
  · cases h

theorem shl_agrees {a : Nat} (ha : a < limit) (amount : Int) : jsShl a amount = rustShl a amount := by
  unfold jsShl rustShl shiftGuard
  by_cases h : 0 ≤ amount ∧ amount ≤ 31
  · have mask : amount.toNat % 32 = amount.toNat := by omega
    have bound : 0 ≤ amount ∧ amount < 32 := by omega
    simp only [h, bound, and_self, ite_true, bind, Except.bind, pure, Except.pure, mask, BitVec.toNat_shiftLeft,
      bits_exact ha, Nat.shiftLeft_eq, limit]
  · have bound : ¬(0 ≤ amount ∧ amount < 32) := by omega
    simp only [h, bound, ite_false]
    rfl

theorem shr_agrees {a : Nat} (ha : a < limit) (amount : Int) : jsShr a amount = rustShr a amount := by
  unfold jsShr rustShr shiftGuard
  by_cases h : 0 ≤ amount ∧ amount ≤ 31
  · have mask : amount.toNat % 32 = amount.toNat := by omega
    have bound : 0 ≤ amount ∧ amount < 32 := by omega
    simp only [h, bound, and_self, ite_true, bind, Except.bind, pure, Except.pure, mask, BitVec.toNat_ushiftRight,
      bits_exact ha, Nat.shiftRight_eq_div_pow]
  · have bound : ¬(0 ≤ amount ∧ amount < 32) := by omega
    simp only [h, bound, ite_false]
    rfl

/-! ## i32: Rust's two's-complement bits, read back as signed Numbers -/

/- An i32 crosses as the Number `x.toInt`. ToInt32 of that Number recovers the
   bits, and the signed read of the result is the Rust value, so `&`, `|`, `^`,
   `~`, `<<` and `>>` need no wrapper (and never produce -0). -/
def toInt32 (n : Int) : BitVec 32 := BitVec.ofInt 32 n

theorem toInt32_exact (x : BitVec 32) : toInt32 x.toInt = x := BitVec.ofInt_toInt

theorem signed_and (x y : BitVec 32) : (toInt32 x.toInt &&& toInt32 y.toInt).toInt = (x &&& y).toInt := by
  simp only [toInt32_exact]
theorem signed_or (x y : BitVec 32) : (toInt32 x.toInt ||| toInt32 y.toInt).toInt = (x ||| y).toInt := by
  simp only [toInt32_exact]
theorem signed_xor (x y : BitVec 32) : (toInt32 x.toInt ^^^ toInt32 y.toInt).toInt = (x ^^^ y).toInt := by
  simp only [toInt32_exact]
theorem signed_not (x : BitVec 32) : (~~~toInt32 x.toInt).toInt = (~~~x).toInt := by
  simp only [toInt32_exact]
theorem signed_shl (x : BitVec 32) {s : Nat} (h : s < 32) :
    (toInt32 x.toInt <<< (s % 32)).toInt = (x <<< s).toInt := by
  simp only [toInt32_exact, Nat.mod_eq_of_lt h]

/-- `>>` on i32 is arithmetic: floor division by 2^s, as in Rust. -/
theorem signed_shr (x : BitVec 32) {s : Nat} (h : s < 32) :
    (toInt32 x.toInt |>.sshiftRight (s % 32)).toInt = x.toInt / (2 ^ s : Nat) := by
  simp only [toInt32_exact, Nat.mod_eq_of_lt h, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

#print axioms rem_agrees
#print axioms div_agrees
#print axioms mul_agrees
#print axioms and_agrees
#print axioms or_agrees
#print axioms xor_agrees
#print axioms not_agrees
#print axioms shl_agrees
#print axioms shr_agrees
#print axioms signed_and
#print axioms signed_not
#print axioms signed_shl
#print axioms signed_shr
end ScalarBitOps
