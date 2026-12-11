import ScalarBitOps

/- `wrapping_*` and `checked_*` methods of u32 and i32 in the default emitter.
   Rust's wrapping arithmetic is ring arithmetic on BitVec 32. JavaScript computes
   the exact Number result (operands are below 2^32, so sums and differences are
   exact) and reduces it with ToUint32 (`>>> 0`) or ToInt32 (`| 0`); `Math.imul`
   is the low 32 bits of the product by specification. Checked helpers return
   `null` or `{ value }`, the layout LlbcOption.lean fixes. This abstract model
   does not prove the emitter, Number arithmetic or an engine;
   tools/wrapping_checked.mjs supplies native-vs-JS execution evidence. -/
namespace ScalarWrapping
open CoreScalar ScalarBitOps

/-- ECMAScript ToUint32 of an integral Number. -/
def toUint32 (n : Int) : Nat := (n % 4294967296).toNat
/-- ECMAScript ToInt32 of an integral Number, read back as a Number. -/
def toInt32 (n : Int) : Int := (BitVec.ofInt 32 n).toInt

/-! ## u32 wrapping: `(a op b) >>> 0` -/

theorem wrapping_add_u32 {a b : Nat} (ha : a < limit) (hb : b < limit) :
    toUint32 (a + b) = (bits a + bits b).toNat := by
  simp only [toUint32, BitVec.toNat_add, bits_exact ha, bits_exact hb]
  unfold limit at *
  omega

theorem wrapping_sub_u32 {a b : Nat} (ha : a < limit) (hb : b < limit) :
    toUint32 ((a : Int) - b) = (bits a - bits b).toNat := by
  simp only [toUint32, BitVec.toNat_sub, bits_exact ha, bits_exact hb]
  unfold limit at *
  omega

theorem wrapping_neg_u32 {a : Nat} (ha : a < limit) :
    toUint32 (0 - (a : Int)) = (-bits a).toNat := by
  simp only [toUint32, BitVec.toNat_neg, bits_exact ha]
  unfold limit at *
  omega

/-- `Math.imul(a, b) >>> 0` is the product modulo 2^32. -/
def imulUnsigned (a b : Nat) : Nat := a * b % 4294967296

theorem wrapping_mul_u32 {a b : Nat} (ha : a < limit) (hb : b < limit) :
    imulUnsigned a b = (bits a * bits b).toNat := by
  simp only [imulUnsigned, BitVec.toNat_mul, bits_exact ha, bits_exact hb]

/-! ## i32 wrapping: `(x op y) | 0` and `Math.imul` -/

theorem wrapping_add_i32 (x y : BitVec 32) : toInt32 (x.toInt + y.toInt) = (x + y).toInt := by
  simp only [toInt32, BitVec.ofInt_add, BitVec.ofInt_toInt]

theorem wrapping_sub_i32 (x y : BitVec 32) : toInt32 (x.toInt - y.toInt) = (x - y).toInt := by
  simp only [toInt32, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt,
    BitVec.sub_eq_add_neg]

theorem wrapping_neg_i32 (x : BitVec 32) : toInt32 (0 - x.toInt) = (-x).toInt := by
  simp only [toInt32, Int.zero_sub, BitVec.ofInt_neg, BitVec.ofInt_toInt]

theorem wrapping_mul_i32 (x y : BitVec 32) : toInt32 (x.toInt * y.toInt) = (x * y).toInt := by
  simp only [toInt32, BitVec.ofInt_mul, BitVec.ofInt_toInt]

/-! ## Checked helpers: `$some(exact, low, high)` -/

def some (value low high : Int) : Option Int :=
  if value < low ∨ value > high then none else Option.some value

def checkedU32 (outcome : Outcome) : Option Int := match outcome with
  | .ok value => Option.some value
  | .error _ => none

theorem checked_add_u32 (a b : Nat) :
    some ((a : Int) + b) 0 4294967295 = checkedU32 (add limit a b) := by
  unfold some checkedU32 add bounded limit
  by_cases h : a + b < 4294967296
  · have range : ¬((a : Int) + b < 0 ∨ (a : Int) + b > 4294967295) := by omega
    simp only [h, range, ite_true, ite_false, Int.natCast_add]
  · have range : (a : Int) + b < 0 ∨ (a : Int) + b > 4294967295 := by omega
    simp only [h, range, ite_true, ite_false]

theorem checked_sub_u32 {a : Nat} (ha : a < limit) (b : Nat) :
    some ((a : Int) - b) 0 4294967295 = checkedU32 (sub a b) := by
  unfold some checkedU32 sub
  unfold limit at ha
  by_cases h : b ≤ a
  · have range : ¬((a : Int) - b < 0 ∨ (a : Int) - b > 4294967295) := by omega
    simp only [h, range, ite_true, ite_false]
    congr 1
    omega
  · have range : (a : Int) - b < 0 ∨ (a : Int) - b > 4294967295 := by omega
    simp only [h, range, ite_true, ite_false]

theorem checked_mul_u32 (a b : Nat) :
    some ((a : Int) * b) 0 4294967295 = checkedU32 (mul limit a b) := by
  unfold some checkedU32 mul bounded limit
  have cast : ((a * b : Nat) : Int) = (a : Int) * b := Int.natCast_mul a b
  by_cases h : a * b < 4294967296
  · have range : ¬((a : Int) * b < 0 ∨ (a : Int) * b > 4294967295) := by omega
    simp only [h, range, ite_true, ite_false, cast]
  · have range : (a : Int) * b < 0 ∨ (a : Int) * b > 4294967295 := by omega
    simp only [h, range, ite_true, ite_false]

/-- Rust's `checked_add`/`checked_sub`/`checked_mul` on i32 return `None` exactly
    when the signed operation overflows, and otherwise the wrapped value. -/
def rustChecked (overflow : Bool) (value : BitVec 32) : Option Int :=
  if overflow then none else Option.some value.toInt

theorem checked_add_i32 (x y : BitVec 32) :
    some (x.toInt + y.toInt) (-2147483648) 2147483647 = rustChecked (x.saddOverflow y) (x + y) := by
  unfold some rustChecked
  by_cases h : x.saddOverflow y = true
  · have range : x.toInt + y.toInt < -2147483648 ∨ x.toInt + y.toInt > 2147483647 := by
      simp only [BitVec.saddOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_true]
  · have range : ¬(x.toInt + y.toInt < -2147483648 ∨ x.toInt + y.toInt > 2147483647) := by
      simp only [BitVec.saddOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_false, Bool.false_eq_true, BitVec.toInt_add_of_not_saddOverflow h]

theorem checked_sub_i32 (x y : BitVec 32) :
    some (x.toInt - y.toInt) (-2147483648) 2147483647 = rustChecked (x.ssubOverflow y) (x - y) := by
  unfold some rustChecked
  by_cases h : x.ssubOverflow y = true
  · have range : x.toInt - y.toInt < -2147483648 ∨ x.toInt - y.toInt > 2147483647 := by
      simp only [BitVec.ssubOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_true]
  · have range : ¬(x.toInt - y.toInt < -2147483648 ∨ x.toInt - y.toInt > 2147483647) := by
      simp only [BitVec.ssubOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_false, Bool.false_eq_true, BitVec.toInt_sub_of_not_ssubOverflow h]

theorem checked_mul_i32 (x y : BitVec 32) :
    some (x.toInt * y.toInt) (-2147483648) 2147483647 = rustChecked (x.smulOverflow y) (x * y) := by
  unfold some rustChecked
  by_cases h : x.smulOverflow y = true
  · have range : x.toInt * y.toInt < -2147483648 ∨ x.toInt * y.toInt > 2147483647 := by
      simp only [BitVec.smulOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_true]
  · have range : ¬(x.toInt * y.toInt < -2147483648 ∨ x.toInt * y.toInt > 2147483647) := by
      simp only [BitVec.smulOverflow, Nat.reduceSub, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, range, ite_false, Bool.false_eq_true, BitVec.toInt_mul_of_not_smulOverflow h]

#print axioms wrapping_add_u32
#print axioms wrapping_sub_u32
#print axioms wrapping_neg_u32
#print axioms wrapping_mul_u32
#print axioms wrapping_add_i32
#print axioms wrapping_sub_i32
#print axioms wrapping_neg_i32
#print axioms wrapping_mul_i32
#print axioms checked_add_u32
#print axioms checked_sub_u32
#print axioms checked_mul_u32
#print axioms checked_add_i32
#print axioms checked_sub_i32
#print axioms checked_mul_i32
end ScalarWrapping
