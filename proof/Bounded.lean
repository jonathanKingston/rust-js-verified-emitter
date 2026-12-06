import Counter

open Aeneas Aeneas.Std Result
open CounterModel

theorem update_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    update_count count increment ⦃ next => next.val ≤ 10 ⦄ := by
  unfold update_count
  split
  · split
    · step with U32.add_spec
      scalar_tac
    · simpa using valid
  · split
    · step with U32.sub_spec
      scalar_tac
    · simpa using valid

theorem counter_update_bounded (counter : Counter) (increment : Bool)
    (valid : counter.count.val ≤ 10) :
    counter.update increment ⦃ next => next.count.val ≤ 10 ⦄ := by
  unfold Counter.update
  step with update_bounded
  assumption

theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    update_mut count increment ⦃ next => next.val ≤ 10 ⦄ := by
  unfold update_mut
  step with counter_update_bounded
  assumption

#print axioms update_mut_bounded
#print axioms update_bounded
#print axioms counter_update_bounded
