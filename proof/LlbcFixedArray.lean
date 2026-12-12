import CoreScalar
import CoreArrays

namespace LlbcFixedArray

/- Model the closed literal lookup after the u32 boundary check. The private
   receiver has no writes, so the value of an immediately consumed loan is
   the element at the checked index. The LLBC shape and emitted bytes have
   separate executable checks. -/
open CoreArrays

def lookup (values : List α) (modulus input : Nat) : Except Error α :=
  checkedIndex values.length (CoreScalar.cast modulus input) >>= get values

theorem lookup_agrees (values : List α) (modulus input : Nat)
    (word : input < 4294967296) (width : 4294967296 ≤ modulus) :
    lookup values modulus input = get values input := by
  unfold lookup
  rw [CoreScalar.widening_identity word width]
  by_cases h : input < values.length
  · simp only [checkedIndex, ite_eq_left h]
    rfl
  · rw [bounds_before_conversion _ _ _ (Nat.le_of_not_gt h),
      get_out_of_bounds _ _ (Nat.le_of_not_gt h)]

theorem both_profiles (values : List α) (input : Nat) (word : input < 4294967296) :
    lookup values (2 ^ 32) input = lookup values (2 ^ 64) input := by
  rw [lookup_agrees values _ input word (by decide),
      lookup_agrees values _ input word (by decide)]

theorem outside_stops_before_read (values : List α) (modulus input : Nat)
    (word : input < 4294967296) (width : 4294967296 ≤ modulus)
    (outside : values.length ≤ input) (later : α → Except Error β) :
    (lookup values modulus input >>= later) = .error .indexOutOfBounds := by
  rw [lookup_agrees values _ input word width, get_out_of_bounds _ _ outside]
  rfl

#print axioms lookup_agrees
#print axioms both_profiles
#print axioms outside_stops_before_read

end LlbcFixedArray
