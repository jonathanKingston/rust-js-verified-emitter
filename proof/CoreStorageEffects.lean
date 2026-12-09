import CoreRecordStorage

/- General action/typed-heap laws only: not a bridge to actual Core Rust type
facts, frame dispatch, borrow provenance, native JS or Oxc source generation. -/
namespace CoreStorageEffects
open CoreRecordStorage

def pure (value : β) : Action α β := fun heap => (.ok value, heap)

theorem pure_bind (value : β) (next : β → Action α γ) :
    bind (pure value) next = next value := rfl

theorem bind_pure (action : Action α β) : bind action pure = action := by
  funext heap
  cases h : action heap with
  | mk outcome changed => cases outcome <;> simp [CoreRecordStorage.bind, pure, h]

theorem bind_associative (first : Action α β) (next : β → Action α γ)
    (last : γ → Action α δ) :
    bind (bind first next) last = bind first (fun value => bind (next value) last) := by
  funext heap
  cases h : first heap with
  | mk outcome changed => cases outcome <;> simp [CoreRecordStorage.bind, h]

abbrev WellTyped (typeAt : Nat → Nat → α → Prop) (heap : Heap α) : Prop :=
  ∀ cell field, typeAt cell field (heap cell field)

theorem update_preserves_typing (typeAt : Nat → Nat → α → Prop) (heap : Heap α)
    (typed : WellTyped typeAt heap) (cell field : Nat) (value : α)
    (valid : typeAt cell field value) : WellTyped typeAt (update heap cell field value) := by
  intro c f
  by_cases hc : c = cell
  · subst c
    by_cases hf : f = field
    · subst f; simpa [update] using valid
    · simpa [update, hf] using typed cell f
  · simpa [update, hc] using typed c f

theorem typed_write_retains_typing (typeAt : Nat → Nat → α → Prop) (heap : Heap α)
    (typed : WellTyped typeAt heap) (handle : Handle) (field : Nat) (value : α)
    (valid : typeAt handle.cell field value) :
    WellTyped typeAt (write handle field value heap).2 := by
  cases h : handle.access with
  | readOnly => simpa [write, h] using typed
  | readWrite => simpa [write, h] using update_preserves_typing typeAt heap typed handle.cell field value valid

end CoreStorageEffects
#print axioms CoreStorageEffects.pure_bind
#print axioms CoreStorageEffects.bind_pure
#print axioms CoreStorageEffects.bind_associative
#print axioms CoreStorageEffects.update_preserves_typing
#print axioms CoreStorageEffects.typed_write_retains_typing
