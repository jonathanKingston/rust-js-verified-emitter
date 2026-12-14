import CoreScalar

/- Unsigned ordering, `u8` truncation and boolean `!` in the default emitter.
   u8, u32 and usize values cross as integer Numbers below 2^32, and the
   ECMAScript relational operators on two finite Numbers compare their
   mathematical values, so `<`, `<=`, `>` and `>=` decide Rust's order on Nat.
   `x & 255` reads the 32-bit pattern of `x`, so `as u8` keeps the low byte of
   a u32 (`% 256`) and of an i32 (two's complement). This is an abstract model:
   it does not prove the emitter, the printer or a JavaScript engine.
   tools/compare_not.mjs compares native Rust and the emitted JS. -/
namespace ScalarCompare
open CoreScalar

def limit : Nat := 4294967296

/-- A JavaScript relational operator on two exact integer Numbers. -/
def jsLt (a b : Nat) : Bool := decide (a < b)
def jsLe (a b : Nat) : Bool := decide (a ≤ b)

/-- `a > b` and `a >= b` evaluate as `b < a` and `b <= a` (ECMAScript
    IsLessThan with swapped operands). -/
def jsGt (a b : Nat) : Bool := jsLt b a
def jsGe (a b : Nat) : Bool := jsLe b a

theorem le_agrees (a b : Nat) : jsLe a b = decide (a ≤ b) := rfl
theorem ge_agrees (a b : Nat) : jsGe a b = decide (a ≥ b) := rfl
theorem gt_agrees (a b : Nat) : jsGt a b = decide (a > b) := rfl

/-- `<=` is exactly the negation of the Lean-generated `$gt`, so the direct
    operator and `!$gt(a, b)` agree. -/
theorem le_not_gt (a b : Nat) : jsLe a b = !jsGt a b := by
  unfold jsLe jsGt jsLt
  by_cases h : a ≤ b
  · have : ¬ b < a := by omega
    simp [h, this]
  · have : b < a := by omega
    simp [h, this]

/-! ## `as u8` -/

def bits (n : Int) : BitVec 32 := BitVec.ofInt 32 n
def jsLowByte (n : Int) : Nat := (bits n &&& 255#32).toNat

theorem u8_from_u32 {a : Nat} (ha : a < limit) : jsLowByte a = CoreScalar.cast 256 a := by
  unfold jsLowByte bits CoreScalar.cast
  rw [BitVec.toNat_and, BitVec.toNat_ofInt]
  have : (255#32).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  unfold limit at ha
  have hlt : ((a : Int) % (2 ^ 32 : Nat)).toNat = a := by omega
  rw [hlt]

/-- An i32 is its two's-complement bits; Rust's `as u8` keeps the low eight. -/
theorem u8_from_i32 (x : BitVec 32) : jsLowByte x.toInt = x.toNat % 256 := by
  unfold jsLowByte bits
  rw [BitVec.ofInt_toInt, BitVec.toNat_and]
  have : (255#32).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Boolean `!` -/

/- `$bool` admits only JavaScript booleans at the boundary, and every bool
   the emitter produces is a comparison or a literal, so `!` sees a boolean
   and is Rust's negation. -/
def jsNot (b : Bool) : Bool := !b
theorem not_agrees (b : Bool) : jsNot b = !b := rfl
theorem not_involutive (b : Bool) : jsNot (jsNot b) = b := by cases b <;> rfl

#print axioms le_not_gt
#print axioms u8_from_u32
#print axioms u8_from_i32
#print axioms not_agrees
end ScalarCompare
