-- Source admission must establish that no effect writes the shared owner.
import Std

namespace LlbcReadonlyOption

def selected (value : Option UInt32) (row : UInt32) : Bool :=
  match value with
  | none => false
  | some id => id == row

theorem repeated_reads_equal_snapshot
    (atTick : Nat → Option UInt32) (initial : Option UInt32) (rows : List (Nat × UInt32))
    (unchanged : ∀ row ∈ rows, atTick row.1 = initial) :
    rows.map (fun row => selected (atTick row.1) row.2) =
      rows.map (fun row => selected initial row.2) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons]
    rw [unchanged row (by simp)]
    rw [ih (fun later member => unchanged later (by simp [member]))]

theorem write_invalidates_snapshot (row : UInt32) :
    selected none row ≠ selected (some row) row := by
  simp [selected]

end LlbcReadonlyOption
#print axioms LlbcReadonlyOption.repeated_reads_equal_snapshot
#print axioms LlbcReadonlyOption.write_invalidates_snapshot
