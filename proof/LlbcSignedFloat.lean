import Std

/-!
Local arithmetic obligations for ordinary signed LLBC operations and f64 casts.

The integer model assumes binary64 rounding is monotone and exact through the
first two overflowing integers. Division uses truncating remainder. The cast
model assumes finite Number truncation and comparison at integral endpoints.
It distinguishes infinities, both zeros and NaN. It does not implement IEEE
arithmetic or prove the decoder, Core validator, Oxc printer or engine correct.
-/
namespace LlbcSignedFloat

def checked (z : Int) : Option Int :=
  if z < -2147483648 ∨ z > 2147483647 then none else some z

-- A successful range check justifies the final JS ToInt32 normalization.
theorem normalize_i32 (z : Int) (lo : -2147483648 ≤ z) (hi : z ≤ 2147483647) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem i32_to_u32 (z : Int) (lo : -2147483648 ≤ z) (hi : z ≤ 2147483647) :
    z % 4294967296 = if z < 0 then z + 4294967296 else z := by
  split <;> omega

theorem u32_to_i32 (z : Int) (lo : 0 ≤ z) (hi : z ≤ 4294967295) :
    (BitVec.ofInt 32 z).toInt = if z < 2147483648 then z else z - 4294967296 := by
  rw [BitVec.toInt_ofInt, Int.bmod_def, Int.emod_eq_of_lt lo (by omega)]
  split <;> split <;> omega

-- Covers multiplication, addition, subtraction and zero minus x. No exactness
-- assumption for large out-of-range products (which may exceed 2^53).
theorem checked_rounded (round : Int → Int)
    (mono : ∀ a b, a ≤ b → round a ≤ round b)
    (exact : ∀ n, -2147483649 ≤ n → n ≤ 2147483648 → round n = n) (z : Int) :
    (checked (round z)).map (fun v => (BitVec.ofInt 32 v).toInt) = checked z := by
  unfold checked
  by_cases low : z < -2147483648
  · have h := mono z (-2147483649) (by omega)
    rw [exact (-2147483649) (by decide) (by decide)] at h
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  by_cases high : z > 2147483647
  · have h := mono 2147483648 z (by omega)
    rw [exact 2147483648 (by decide) (by decide)] at h
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  rw [exact _ (by omega) (by omega), ite_eq_right (by omega)]
  exact congrArg some (normalize_i32 z (by omega) (by omega))

def divRem (n d : Int) : Option (Int × Int) :=
  if d = 0 then none else
  if n = -2147483648 ∧ d = -1 then none else some (n.tdiv d, n.tmod d)

-- The numerator n - n % d is a multiple of d on either sign. Hence exact
-- division suffices after guarding both panic cases, including MIN % -1.
theorem guarded_div_rem (n d : Int) :
    (if d = 0 ∨ n = -2147483648 ∧ d = -1 then none
     else some ((n - n.tmod d).tdiv d, n.tmod d)) = divRem n d := by
  unfold divRem
  by_cases hd : d = 0
  · simp [hd]
  have h : n - n.tmod d = n.tdiv d * d := by
    have := Int.tdiv_mul_add_tmod n d
    omega
  simp [hd, h, Int.mul_tdiv_cancel _ hd]

theorem shift_guard (shift : Int → Int) (count : Int) :
    (if count < 0 ∨ count ≥ 32 then none else some (shift (count % 32))) =
    (if 0 ≤ count ∧ count < 32 then some (shift count) else none) := by
  by_cases h : 0 ≤ count ∧ count < 32
  · rw [ite_eq_right (by omega), ite_eq_left h, Int.emod_eq_of_lt h.1 h.2]
  · rw [ite_eq_left (by omega), ite_eq_right h]

-- Represent the finite input by truncation and the sign of the residual.
-- A value just above MAX (or below MIN) can compare outside the range even
-- though its truncation equals the endpoint. The guard checks this case.
inductive Number where
  | nan | negInf | posInf | negZero | finite (truncated residualSign : Int)

def saturate (lo hi : Int) : Number → Int
  | .nan | .negZero => 0
  | .negInf => lo
  | .posInf => hi
  | .finite z _ => min hi (max lo z)

def clamp (lo hi : Int) : Number → Number
  | .nan => .nan
  | .negZero => .negZero
  | .negInf => .finite lo 0
  | .posInf => .finite hi 0
  | .finite z r =>
    if z < lo ∨ z = lo ∧ r < 0 then .finite lo 0
    else if z > hi ∨ z = hi ∧ r > 0 then .finite hi 0
    else .finite z r

def normalize (convert : Int → Int) : Number → Int
  | .finite z _ => convert z
  | _ => 0

theorem clamp_then_convert (lo hi : Int) (ordered : lo ≤ hi)
    (convert : Int → Int) (convert_eq : ∀ z, lo ≤ z → z ≤ hi → convert z = z)
    (x : Number) : normalize convert (clamp lo hi x) = saturate lo hi x := by
  cases x with
  | finite z r =>
    simp only [clamp, saturate]
    split
    · rw [normalize, convert_eq lo (by omega) ordered]
      omega
    · split
      · rw [normalize, convert_eq hi ordered (by omega)]
        omega
      · rw [normalize, convert_eq z (by omega) (by omega)]
        omega
  | negInf => exact convert_eq lo (by omega) ordered
  | posInf => exact convert_eq hi ordered (by omega)
  | _ => rfl

theorem f64_to_i32 (x : Number) :
    normalize (fun z => (BitVec.ofInt 32 z).toInt) (clamp (-2147483648) 2147483647 x)
    = saturate (-2147483648) 2147483647 x :=
  clamp_then_convert _ _ (by decide) _ normalize_i32 x

theorem f64_to_u32 (x : Number) :
    normalize (fun z => z % 4294967296) (clamp 0 4294967295 x)
    = saturate 0 4294967295 x :=
  clamp_then_convert _ _ (by decide) _ (fun _ lo hi => Int.emod_eq_of_lt lo (by omega)) x

#print axioms i32_to_u32
#print axioms u32_to_i32
#print axioms checked_rounded
#print axioms guarded_div_rem
#print axioms shift_guard
#print axioms f64_to_i32
#print axioms f64_to_u32

end LlbcSignedFloat
