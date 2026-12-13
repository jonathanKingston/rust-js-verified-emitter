import Std

/-! Logical operators on typed field observations. The field read, validation
and exact integer arithmetic are assumptions of this local model. -/
namespace ProductOperators

def checked (n : Int) : Option Int :=
  if -2147483648 ≤ n ∧ n ≤ 2147483647 then some n else none

theorem in_range (n : Int) :
    checked n = some n ↔ -2147483648 ≤ n ∧ n ≤ 2147483647 := by
  unfold checked
  split <;> simp_all

theorem doubled (n : Int) :
    checked (n * 2) = some (n * 2) ↔ -1073741824 ≤ n ∧ n ≤ 1073741823 := by
  rw [in_range]
  omega

theorem negative_scale (n : Int) :
    checked (-3 * n) = some (-3 * n) ↔ -715827882 ≤ n ∧ n ≤ 715827882 := by
  rw [in_range]
  omega

theorem negate_observation (v : Except ε Bool) :
    v.map (fun b => b == false) = v.map Bool.not := by
  cases v with
  | error => rfl
  | ok b => cases b <;> rfl

theorem first_overflow : checked (1073741824 * 2) = none := by rfl

#print axioms in_range
#print axioms doubled
#print axioms negative_scale
#print axioms negate_observation
#print axioms first_overflow
end ProductOperators
