import Std

/- Value transfer and a conditional destructor flag. The LLBC source plan has
   to establish the premises. Neither source validation nor JS heap effects
   are proved by these model equations. -/
namespace CoreMovedVector

structure Slots (α : Type) where
  source : Option α
  field : Option α

def moveToField (slots : Slots α) : Option (Slots α) :=
  match slots.source with
  | none => none
  | some value => some ⟨none, some value⟩

def conditionalDrop (slots : Slots α) : Slots α × Bool :=
  match slots.source with
  | none => (slots, false)
  | some _ => (⟨none, slots.field⟩, true)

theorem move_preserves_payload (value : α) (old : Option α) :
    moveToField ⟨some value, old⟩ = some ⟨none, some value⟩ := rfl

theorem moved_source_drop_is_vacuous (value : α) :
    conditionalDrop (Slots.mk none (some value)) =
      (Slots.mk none (some value), false) := rfl

theorem live_source_is_not_silently_skipped (value : α) (field : Option α) :
    (conditionalDrop (Slots.mk (some value) field)).2 = true := rfl

-- A fresh temporary can relay an owned value into a product. Conditional
-- cleanup sees the temporary first and then the original owner. Return the
-- two release flags in that order, including the uninitialized case.
def relay (input : Option α) : Option (Option α × Bool × Bool) := do
  let original ← moveToField ⟨input, none⟩
  let temporary ← moveToField ⟨original.field, none⟩
  let (result, inner) := conditionalDrop temporary
  let (_, outer) := conditionalDrop ⟨original.source, none⟩
  pure (result.field, inner, outer)

theorem relay_exact (input : Option α) (value : α) (inner outer : Bool) :
    relay input = some (some value, inner, outer) ↔
      input = some value ∧ inner = false ∧ outer = false := by
  cases input <;> simp [relay, moveToField, conditionalDrop, eq_comm]

theorem relay_refuses_absent : relay (none : Option α) = none := by
  rfl

end CoreMovedVector
#print axioms CoreMovedVector.move_preserves_payload
#print axioms CoreMovedVector.moved_source_drop_is_vacuous
#print axioms CoreMovedVector.live_source_is_not_silently_skipped
#print axioms CoreMovedVector.relay_exact
#print axioms CoreMovedVector.relay_refuses_absent
