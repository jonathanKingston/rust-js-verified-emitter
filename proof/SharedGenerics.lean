import Generics

/-!
Source-side equations for the private immutable product specializations.
Each equation uses the generic Aeneas extraction, including the original
order of checked additions. These do not certify the JS printer or the
implementation of the LLBC rewriter.
-/

open Aeneas Aeneas.Std Result GenericsModel

namespace SharedGenerics

/-- The functional extraction shares an area computation. Charon keeps
the two reads. Re-evaluating the same pure result preserves all outcomes.
No such claim is made for a live host load or a mutable receiver. -/
theorem doubled_reads {T : Type} (inst : Shape T) (record : T)
    (silent : ∀ i k, inst.area record ≠ .vis i k) :
    Shape.doubled.default inst record = (do
      let x ← inst.area record
      let y ← inst.area record
      x + y) := by
  unfold Shape.doubled.default
  cases h : inst.area record <;> simp
  exact (silent _ _ h).elim

theorem pair_views (left right : U32) (a b : Bool) :
    swapped_left left right = ok right ∧ swapped_flag a b = ok a := by
  simp [swapped_left, swapped_flag, swap]

theorem mixed_views (s w h : U32) :
    mixed s w h = (do
      let a ← (do
        let square ← s + s
        let rect ← w + h
        square + rect)
      let b ← (do
        let rect ← w + h
        let square ← s + s
        rect + square)
      a + b) := rfl

theorem scores_views (s w : U32) :
    scores s w = (do
      let a ← (do
        let label ← Square.Insts.GenericsLabelled.label { side := s }
        let total ← (do
          let x ← s + s
          x + x)
        label + total)
      let b ← (do
        let label ← Rect.Insts.GenericsLabelled.label { width := w, height := 0#u32 }
        let doubled ← (do
          let area ← w + 0#u32
          area + 1#u32)
        label + doubled)
      a + b) := rfl

theorem tile_view {T : Type} (inst : Size T) (copy : core.marker.Copy T) (value : T) :
    total (Tile.Insts.GenericsShape inst copy) { value } = (do
      let a ← (do let n ← inst.size value; n + 1#u32)
      a + a) := rfl

theorem sides : sides_total = (do
    let x ← Square.Insts.GenericsShape.sides
    let y ← Rect.Insts.GenericsShape.sides
    x + y) := rfl

end SharedGenerics

#print axioms SharedGenerics.doubled_reads
#print axioms SharedGenerics.pair_views
#print axioms SharedGenerics.mixed_views
#print axioms SharedGenerics.scores_views
#print axioms SharedGenerics.tile_view
#print axioms SharedGenerics.sides
