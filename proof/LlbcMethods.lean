import Std

/-! Integer models for LlbcMethods. LlbcWords already checks the quotient
and rounded-product guards. These lemmas assume the JS integer conversion
and shift rules and exact binary64 arithmetic inside the stated bounds.
They do not prove LLBC admission or JavaScript source printing. -/
namespace LlbcMethods

-- Both half products are exact integers. The signed shift of the second
-- partial product can add/subtract at most 2^31 to/from the first partial.
theorem exact_partials (a b : Nat) (ha : a < 2^32) (hb : b < 2^32) :
    (a % 65536)*b + 2^31 < 2^53 ∧ (a / 65536)*b < 2^53 := by
  have low := Nat.mul_le_mul (show a % 65536 ≤ 65535 by omega) (show b ≤ 4294967295 by omega)
  have high := Nat.mul_le_mul (show a / 65536 ≤ 65535 by omega) (show b ≤ 4294967295 by omega)
  omega

-- Model JS << 16 as an arbitrary signed representative of the residue.
-- Any sign extension disappears with the final >>> 0.
theorem wrapping_product (a b shifted : Int)
    (h : shifted % 4294967296 = (65536 * ((a / 65536) * b)) % 4294967296) :
    ((a % 65536) * b + shifted) % 4294967296 = (a * b) % 4294967296 := by
  have split : a % 65536 + 65536 * (a / 65536) = a := by omega
  have eq : (a % 65536) * b + 65536 * ((a / 65536) * b) = a * b := by
    rw [← Int.mul_assoc, ← Int.add_mul, split]
  rw [Int.add_emod, h, ← Int.add_emod, eq]

theorem wrapping_count (n : Nat) : (n &&& 31) < 32 ∧ (n &&& 31) = n % 32 := by
  have h : n &&& 31 = n % 32 := Nat.and_two_pow_sub_one_eq_mod n 5
  omega

theorem checked_add (a b : Nat) :
    (if a + b > 4294967295 then none else some (a + b)) =
    (if a + b < 2^32 then some (a + b) else none) := by
  split <;> split <;> first | rfl | omega

theorem checked_sub (a b : Nat) :
    (if (a : Int) - b < 0 then none else some ((a : Int) - b).toNat) =
    (if b ≤ a then some (a - b) else none) := by
  split <;> split <;> first | rfl | omega | congr 1 <;> omega

theorem checked_rem (a b : Nat) :
    (if b = 0 then none else some (a % b)) =
    (if 0 < b then some (a % b) else none) := by
  split <;> split <;> first | rfl | omega

#print axioms exact_partials
#print axioms wrapping_product
#print axioms wrapping_count
#print axioms checked_add
#print axioms checked_sub
#print axioms checked_rem

-- Casting both operands to u32 and interpreting the final result as i32
-- preserves low bits for all three wrapping operations (negation uses 0-x).
theorem signed_low_bits (x y : Int) :
    ((x % 4294967296) + (y % 4294967296)) % 4294967296 = (x+y) % 4294967296 ∧
    ((x % 4294967296) - (y % 4294967296)) % 4294967296 = (x-y) % 4294967296 ∧
    ((x % 4294967296) * (y % 4294967296)) % 4294967296 = (x*y) % 4294967296 := by
  exact ⟨(Int.add_emod ..).symm, (Int.sub_emod ..).symm, (Int.mul_emod ..).symm⟩

theorem signed_in_range (value : Int) :
    (if value < -2147483648 ∨ value > 2147483647 then none else some value) =
    (if -(2^31) ≤ value ∧ value < 2^31 then some value else none) := by
  split <;> split <;> first | rfl | omega

-- Both signed division and remainder refuse MIN/-1, including its
-- mathematically representable remainder. A Rust method returns None.
theorem signed_partial (op : Int → Int → Int) (a b : Int) :
    (if b = 0 ∨ a = -2147483648 ∧ b = -1 then none else some (op a b)) =
    (if b = 0 then none else if a = -(2^31) ∧ b = -1 then none else some (op a b)) := by
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

#print axioms signed_low_bits
#print axioms signed_in_range
#print axioms signed_partial
end LlbcMethods
