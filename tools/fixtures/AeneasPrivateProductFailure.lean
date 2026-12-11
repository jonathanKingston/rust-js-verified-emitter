import Mutation
open Aeneas.Std

theorem source_overflow_has_no_returned_snapshot (previous : MutationSource.ScalarState) :
    MutationSource.overwrite_and_add previous 4294967295#u32 1#u32 = .fail .integerOverflow := by
  have overflow : (4294967295#u32 + 1#u32) = (Result.fail .integerOverflow : Result U32) := by
    change UScalar.tryMk .U32 4294967296 = Result.fail .integerOverflow
    rfl
  simp [MutationSource.overwrite_and_add, overflow]

#print axioms source_overflow_has_no_returned_snapshot
