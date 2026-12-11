import Generics

/-!
# Generics and static trait dispatch

Aeneas extracts `tools/generics.rs` from the same generic LLBC that the default
emitter reads. In the extracted model a trait bound is an instance argument; the
emitter instead monomorphises, resolving each trait clause to the impl at the
call site and calling that impl's method directly. The `dispatch_*` lemmas state
that the instance-passing model reduces to exactly those direct calls, including
an inherited default method, an overriding method and a supertrait reached
through a parent clause. The remaining lemmas are behaviour proofs over the
extracted Rust.
-/

open Aeneas Aeneas.Std Result
open GenericsModel

/-- `pick` never inspects its `Copy` instance, so every instance the emitter
generates for it computes the same choice. -/
theorem pick_eq {T : Type} (inst : core.marker.Copy T) (first : Bool) (left right : T) :
    pick inst first left right = ok (if first then left else right) := by
  cases first <;> rfl

theorem dispatch_inherited_default (shape : Square) :
    total Square.Insts.GenericsShape shape =
      Shape.doubled.default Square.Insts.GenericsShape shape := rfl

theorem dispatch_override (shape : Rect) :
    forward Rect.Insts.GenericsShape shape = Rect.Insts.GenericsShape.doubled shape := rfl

theorem dispatch_supertrait (item : Square) :
    ranked Square.Insts.GenericsLabelled item =
      (do
        let label ← Square.Insts.GenericsLabelled.label item
        let doubled ← Shape.doubled.default Square.Insts.GenericsShape item
        label + doubled) := rfl

theorem dispatch_method_generic (square : Square) (rect : Rect) :
    Square.Insts.GenericsPairing.plus Rect.Insts.GenericsShape square rect =
      (do
        let left ← Square.Insts.GenericsShape.area square
        let right ← Rect.Insts.GenericsShape.area rect
        left + right) := rfl

theorem dispatch_associated : corners Square.Insts.GenericsShape = ok 4#u32 := rfl

theorem chosen_total_eq (first : Bool) (side width : U32) :
    chosen_total first side width =
      (do
        let square ← square_total side
        let rect ← total Rect.Insts.GenericsShape { width, height := width }
        ok (if first then square else rect)) := by
  unfold chosen_total square_total
  cases first <;> rfl

/-- A square's total is four sides, and it is defined unless that overflows. -/
theorem square_total_spec (side : U32) (room : 4 * side.val ≤ U32.max) :
    square_total side ⦃ total => total.val = 4 * side.val ⦄ := by
  have unfolded : square_total side = (do let area ← side + side; area + area) := rfl
  rw [unfolded]
  step with U32.add_spec
  step with U32.add_spec
  scalar_tac

/-- `swap` exchanges the fields at every element type, so each struct instance
the emitter generates for `Pair` behaves the same. -/
theorem swap_eq {T : Type} (inst : core.marker.Copy T) (pair : Pair T) :
    swap inst pair = ok { left := pair.right, right := pair.left } := rfl

/-- A generic impl's clause is resolved per instance: `Tile<bool>` reaches the
`bool` impl of `Size`. -/
theorem dispatch_generic_impl (tile : Tile Bool) :
    total (Tile.Insts.GenericsShape Bool.Insts.GenericsSize core.marker.CopyBool) tile =
      (do
        let area ← Tile.Insts.GenericsShape.area Bool.Insts.GenericsSize
          core.marker.CopyBool tile
        area + area) := rfl

/-- For every `Shape` instance, not only the ones the fixture uses, `repeat`
sums the area `times` times and is defined unless that sum overflows. This is
the property each monomorphic copy of `repeat` inherits. -/
theorem repeat_spec {S : Type} (inst : Shape S) (shape : S) (area : U32)
    (measured : inst.area shape = ok area) :
    ∀ (n : Nat) (times : U32), times.val = n → n * area.val ≤ U32.max →
      «repeat» inst shape times ⦃ sum => sum.val = n * area.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro times counted _
    have zero : times = 0#u32 := by scalar_tac
    rw [«repeat»]
    simp [zero]
  | succ n ih =>
    intro times counted room
    have nonzero : times ≠ 0#u32 := by
      intro h; subst h; simp at counted
    rw [«repeat»]
    simp only [nonzero, ite_false, measured]
    step with U32.sub_spec
    step with ih
    have total : area.val + n * area.val = (n + 1) * area.val := by ring
    step with U32.add_spec
    scalar_tac

#print axioms repeat_spec
#print axioms swap_eq
#print axioms pick_eq
#print axioms dispatch_supertrait
#print axioms chosen_total_eq
#print axioms square_total_spec
