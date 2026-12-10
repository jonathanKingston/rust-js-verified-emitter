import CoreRecords
namespace CoreRecordPaths
structure Lens (source target : Type) where
  get : source → target
  put : source → target → source
structure Laws (lens : Lens source target) : Prop where
  get_put : ∀ s v, lens.get (lens.put s v) = v
  put_get : ∀ s, lens.put s (lens.get s) = s
  put_put : ∀ s x y, lens.put (lens.put s x) y = lens.put s y
variable {α β γ δ : Type}
def compose (outer : Lens α β) (inner : Lens β γ) : Lens α γ :=
  ⟨fun s => inner.get (outer.get s), fun s v => outer.put s (inner.put (outer.get s) v)⟩
theorem composition_is_lawful (outer : Lens α β) (inner : Lens β γ)
    (ho : Laws outer) (hi : Laws inner) : Laws (compose outer inner) := by
  constructor
  · intro s v; simp [compose, ho.get_put, hi.get_put]
  · intro s; simp [compose, ho.put_get, hi.put_get]
  · intro s x y; simp [compose, ho.get_put, hi.put_put, ho.put_put]
theorem composition_keeps_outer_observer (outer : Lens α β) (inner : Lens β γ)
    (observe : α → δ) (frame : ∀ s v, observe (outer.put s v) = observe s) (s : α) (v : γ) :
    observe ((compose outer inner).put s v) = observe s := by simp [compose, frame]
theorem compose_associative (a : Lens α β) (b : Lens β γ) (c : Lens γ δ) :
    compose (compose a b) c = compose a (compose b c) := rfl
variable {n tag : Nat} {fields : Fin n → Type}
def fieldLens (index : Fin n) : Lens (CoreRecords.Record tag fields) (fields index) :=
  ⟨fun s => s.get index, fun s v => CoreRecords.replace s index v⟩
theorem field_lens_is_lawful (index : Fin n) : Laws (fieldLens (tag := tag) (fields := fields) index) := by
  constructor
  · intro s v; simp [fieldLens, CoreRecords.project_replaced]
  · intro s; apply CoreRecords.record_ext; intro other
    by_cases h : other = index
    · subst other; simp [fieldLens, CoreRecords.replace]
    · simp [fieldLens, CoreRecords.replace, h]
  · intro s x y; exact CoreRecords.last_write_wins s index x y
end CoreRecordPaths
#print axioms CoreRecordPaths.composition_is_lawful
#print axioms CoreRecordPaths.composition_keeps_outer_observer
#print axioms CoreRecordPaths.compose_associative
#print axioms CoreRecordPaths.field_lens_is_lawful
