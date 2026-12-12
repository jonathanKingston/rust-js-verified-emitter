import Std

/-! Integer obligations of the checked u32 word lowering.

The binary64 exactness and monotonicity premises, operand evaluation,
and the correspondence of the Oxc printer with JS remain separate obligations.
The interpreter and generated module are compared with Rust in verify_shared_words.
-/
namespace LlbcWords

def checkedDiv (x y : Nat) : Option Nat :=
  if y = 0 then none else some (x / y)

def usingRemainder (x y : Nat) : Option Nat :=
  if y = 0 then none else some (if x = 0 then x else (x - x % y) / y)

theorem div_guard_and_quotient (x y : Nat) :
    usingRemainder x y = checkedDiv x y := by
  unfold usingRemainder checkedDiv
  by_cases hy : y = 0
  · simp [hy]
  by_cases hx : x = 0
  · simp [hy, hx]
  have mul : x - x % y = y * (x / y) := by
    have := Nat.mod_add_div x y
    omega
  simp [hy, hx, mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy)]

-- Checking first prevents truncating a large overflowing product to u32.
-- Only the in-range products and the single threshold must be exact.
theorem mul_guard (round : Nat → Nat)
    (mono : ∀ a b, a ≤ b → round a ≤ round b)
    (exact : ∀ a, a ≤ 2^32 → round a = a) (x y : Nat) :
    (if round (x*y) > 2^32-1 then none else some (round (x*y))) =
    (if x*y ≥ 2^32 then none else some (x*y)) := by
  by_cases h : x*y ≥ 2^32
  · have := mono (2^32) (x*y) h
    rw [exact _ (Nat.le_refl _)] at this
    rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [exact _ (by omega), ite_eq_right h, ite_eq_right (by omega)]

-- Applies to both left and unsigned right shifts after word normalization.
theorem shift_guard (shift : BitVec 32 → Nat → BitVec 32)
    (x : BitVec 32) (amount : Nat) :
    (if amount ≥ 32 then none else some (shift x (amount % 32))) =
    (if amount < 32 then some (shift x amount) else none) := by
  by_cases h : amount < 32
  · simp [h, Nat.not_le.mpr h, Nat.mod_eq_of_lt h]
  · simp [h, Nat.le_of_not_gt h]

theorem complement_as_xor (x : BitVec 32) :
    x ^^^ (0xffffffff : BitVec 32) = ~~~x := by
  change x ^^^ BitVec.allOnes 32 = ~~~x
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not, Bool.xor_true]

#print axioms div_guard_and_quotient
#print axioms mul_guard
#print axioms shift_guard
#print axioms complement_as_xor
end LlbcWords
