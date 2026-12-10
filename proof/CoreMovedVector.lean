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

end CoreMovedVector
#print axioms CoreMovedVector.move_preserves_payload
#print axioms CoreMovedVector.moved_source_drop_is_vacuous
#print axioms CoreMovedVector.live_source_is_not_silently_skipped
