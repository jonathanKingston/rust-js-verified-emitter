import Std

/- Small alias/error-state model only. It does not prove the Rust storage API,
nominal/layout/profile validation, nested graph copying, source borrow validity,
Core interpreter integration, Oxc or native JavaScript heap behavior. -/
namespace CoreRecordStorage
inductive Access where | readOnly | readWrite deriving DecidableEq
structure Handle where
  cell : Nat
  access : Access
inductive Error where | readOnly | panic deriving DecidableEq
abbrev Heap (α : Type) := Nat → Nat → α
abbrev Action (α β : Type) := Heap α → Except Error β × Heap α

def read (heap : Heap α) (handle : Handle) (field : Nat) : α := heap handle.cell field
def update (heap : Heap α) (cell field : Nat) (value : α) : Heap α :=
  fun c f => if c = cell then if f = field then value else heap c f else heap c f

def write (handle : Handle) (field : Nat) (value : α) : Action α Unit := fun heap =>
  match handle.access with
  | .readOnly => (.error .readOnly, heap)
  | .readWrite => (.ok (), update heap handle.cell field value)
def fail (error : Error) : Action α β := fun heap => (.error error, heap)
def bind (first : Action α β) (next : β → Action α γ) : Action α γ := fun heap =>
  let (outcome, changed) := first heap
  match outcome with
  | .error error => (.error error, changed)
  | .ok value => next value changed

theorem alias_reads_write (heap : Heap α) (a b : Handle) (field : Nat) (value : α)
    (alias : a.cell = b.cell) : read (update heap a.cell field value) b field = value := by
  simp [read, update, ← alias]

theorem unrelated_cell_unchanged (heap : Heap α) (a b : Handle) (field observed : Nat)
    (value : α) (distinct : b.cell ≠ a.cell) :
    read (update heap a.cell field value) b observed = read heap b observed := by
  simp [read, update, distinct]

theorem other_field_unchanged (heap : Heap α) (handle : Handle) (field observed : Nat)
    (value : α) (distinct : observed ≠ field) :
    read (update heap handle.cell field value) handle observed = read heap handle observed := by
  simp [read, update, distinct]

theorem last_write_wins (heap : Heap α) (cell field : Nat) (first last : α) :
    update (update heap cell field first) cell field last = update heap cell field last := by
  funext c f
  by_cases hc : c = cell <;> by_cases hf : f = field <;> simp [update, hc, hf]

theorem readonly_rejects_without_change (heap : Heap α) (handle : Handle)
    (field : Nat) (value : α) :
    write { handle with access := .readOnly } field value heap = (.error .readOnly, heap) := rfl

theorem failure_retains_prior_write (heap : Heap α) (handle : Handle)
    (field : Nat) (value : α) :
    bind (write { handle with access := .readWrite } field value)
      (fun _ => fail .panic (β := Unit)) heap =
      (.error .panic, update heap handle.cell field value) := rfl

theorem failure_skips_continuation (heap : Heap α) (error : Error) (next : β → Action α γ) :
    bind (fail error) next heap = (.error error, heap) := rfl
end CoreRecordStorage
#print axioms CoreRecordStorage.alias_reads_write
#print axioms CoreRecordStorage.unrelated_cell_unchanged
#print axioms CoreRecordStorage.other_field_unchanged
#print axioms CoreRecordStorage.last_write_wins
#print axioms CoreRecordStorage.readonly_rejects_without_change
#print axioms CoreRecordStorage.failure_retains_prior_write
#print axioms CoreRecordStorage.failure_skips_continuation
