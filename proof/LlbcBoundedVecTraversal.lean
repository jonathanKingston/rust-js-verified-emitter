import Lean

namespace LlbcBoundedVecTraversal

def arrayCap : Nat := 4294967295

def Invariant (inputLength counter outputLength : Nat) : Prop :=
  outputLength = counter ∧ counter ≤ inputLength ∧ inputLength ≤ arrayCap

theorem initial (bounded : inputLength ≤ arrayCap) :
    Invariant inputLength 0 0 := by
  exact ⟨rfl, Nat.zero_le _, bounded⟩

theorem successful_step
    (inv : Invariant inputLength counter outputLength)
    (guard : counter < inputLength) :
    outputLength < arrayCap ∧ counter + 1 ≤ arrayCap ∧
    Invariant inputLength (counter + 1) (outputLength + 1) := by
  rcases inv with ⟨equal, _, bounded⟩
  exact ⟨by omega, by omega, by exact ⟨by omega, by omega, bounded⟩⟩

theorem finished
    (inv : Invariant inputLength counter outputLength)
    (stop : ¬ counter < inputLength) :
    outputLength = inputLength := by
  rcases inv with ⟨equal, within, _⟩
  omega

theorem wider_input_case (wide : arrayCap < inputLength) :
    arrayCap < inputLength ∧ ¬ arrayCap < arrayCap ∧ ¬ arrayCap + 1 ≤ arrayCap := by
  exact ⟨wide, by omega, by omega⟩

theorem preserves_ordered_prefix {input : List α} {output : List β}
    (copy : α → β)
    (prefixEq : output = (input.take counter).map copy)
    (guard : counter < input.length) :
    output ++ [copy input[counter]] = (input.take (counter + 1)).map copy := by
  rw [prefixEq, List.take_succ_eq_append_getElem guard, List.map_append]
  rfl

theorem ordered_final_output {input : List α} {output : List β}
    (copy : α → β)
    (prefixEq : output = (input.take counter).map copy)
    (stop : ¬ counter < input.length) :
    output = input.map copy := by
  rw [prefixEq, List.take_of_length_le (Nat.le_of_not_gt stop)]

#print axioms initial
#print axioms successful_step
#print axioms finished
#print axioms wider_input_case
#print axioms preserves_ordered_prefix
#print axioms ordered_final_output

end LlbcBoundedVecTraversal
