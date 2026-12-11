import CoreRecordStorage

/- A child-identity model with fixed record edges. The implementation still
requires source liveness checks, nominal typing, and Core/JS heap validation. -/
namespace LlbcProjectedRecord
open CoreRecordStorage

def project (child : Nat → Nat → Nat) (handle : Handle) (field : Nat) : Handle :=
  { cell := child handle.cell field, access := handle.access }

def path (child : Nat → Nat → Nat) (handle : Handle) (fields : List Nat) : Handle :=
  fields.foldl (project child) handle

theorem path_append (child : Nat → Nat → Nat) (handle : Handle) (first last : List Nat) :
    path child handle (first ++ last) = path child (path child handle first) last :=
  List.foldl_append ..

theorem project_retains_access (child : Nat → Nat → Nat) (handle : Handle) (field : Nat) :
    (project child handle field).access = handle.access := rfl

theorem sibling_unchanged (child : Nat → Nat → Nat) (handle : Handle) (heap : Heap α)
    (selected sibling field observed : Nat) (value : α)
    (fresh : child handle.cell sibling ≠ child handle.cell selected) :
    read (update heap (project child handle selected).cell field value)
      (project child handle sibling) observed =
    read heap (project child handle sibling) observed :=
  unrelated_cell_unchanged heap _ _ field observed value fresh

theorem failure_retains_projected_write (child : Nat → Nat → Nat) (handle : Handle)
    (heap : Heap α) (selected field : Nat) (value : α) :
    bind (write (project child { handle with access := .readWrite } selected) field value)
      (fun _ => fail .panic (β := Unit)) heap =
    (.error .panic, update heap (child handle.cell selected) field value) := rfl

end LlbcProjectedRecord

#print axioms LlbcProjectedRecord.path_append
#print axioms LlbcProjectedRecord.project_retains_access
#print axioms LlbcProjectedRecord.sibling_unchanged
#print axioms LlbcProjectedRecord.failure_retains_projected_write
