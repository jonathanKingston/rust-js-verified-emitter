import Lean

namespace LlbcConditionalVectorTraversal

def cap : Nat := 4294967295

def Invariant (input processed active selected : Nat) : Prop :=
  active ≤ processed ∧ selected ≤ processed ∧ processed ≤ input ∧ input ≤ cap

def bump (n : Nat) (count : Bool) : Nat := if count then n + 1 else n

theorem initially (bounded : input ≤ cap) : Invariant input 0 0 0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, bounded⟩

theorem step (inv : Invariant input processed active selected) (guard : processed < input)
    (isActive takeRow : Bool) :
    active < cap ∧ selected < cap ∧ processed + 1 ≤ cap ∧
    Invariant input (processed + 1) (bump active isActive) (bump selected takeRow) := by
  rcases inv with ⟨activeWithin, selectedWithin, _, bound⟩
  refine ⟨by omega, by omega, by omega, ?_⟩
  cases isActive <;> cases takeRow <;> simp [Invariant, bump] <;> omega

theorem finished (inv : Invariant input processed active selected) (stop : ¬ processed < input) :
    processed = input ∧ active ≤ input ∧ selected ≤ input := by
  rcases inv with ⟨_, _, _, _⟩
  omega

def selectedRow (takeRow : α → Bool) (copy : α → β) (row : α) : List β :=
  if takeRow row then [copy row] else []

theorem preserves_ordered_prefix {input : List α} {output : List β}
    (takeRow : α → Bool) (copy : α → β)
    (prefixEq : output = (input.take processed).flatMap (selectedRow takeRow copy))
    (guard : processed < input.length) :
    output ++ selectedRow takeRow copy input[processed] =
      (input.take (processed + 1)).flatMap (selectedRow takeRow copy) := by
  rw [prefixEq, List.take_succ_eq_append_getElem guard, List.flatMap_append]
  simp

#print axioms initially
#print axioms step
#print axioms finished
#print axioms preserves_ordered_prefix

end LlbcConditionalVectorTraversal
