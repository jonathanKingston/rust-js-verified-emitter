import CoreScalar
import CoreByteSlices
/- Small immutable model for reusing a completed true bounds guard. This does
   not prove the actual backwards search, SSA/edge substitution, JS getter
   effects, canonical ABI, NumericIndex builder or Oxc printing preserves Core. -/
namespace CoreByteBoundsReuse
open CoreByteSlices

theorem true_guard_static_cap (view : View) (index : Nat) (guard : index < view.bytes.length) :
    index < 4294967295 := by
  have := view.bounded
  omega

theorem lossless_widen (index target : Nat) (small : index < 4294967296)
    (width : 4294967296 ≤ target) : CoreScalar.cast target index = index :=
  CoreScalar.widening_identity small width

-- Copy/edge premises explicitly refer to both operands, so a simultaneous
-- reorder preserves the relation only with the corresponding view and index.
theorem copied_edge_lookup (source target : View) (index transferred : Nat)
    (sameView : target = source) (sameIndex : transferred = index)
    (guard : index < source.bytes.length) :
    transferred < 4294967295 ∧ read target transferred = .ok source.bytes[index] := by
  subst target
  subst transferred
  exact ⟨true_guard_static_cap source index guard, read_in_bounds source index guard⟩

def staticallyCheckedRead (view : View) (index : Nat) : Except Unit Byte :=
  if index < 4294967295 then read view index else .error ()

theorem reuse_true_guard (view : View) (index : Nat) (guard : index < view.bytes.length) :
    staticallyCheckedRead view index = .ok view.bytes[index] := by
  simp [staticallyCheckedRead, true_guard_static_cap view index guard, read_in_bounds view index guard]
end CoreByteBoundsReuse
#print axioms CoreByteBoundsReuse.true_guard_static_cap
#print axioms CoreByteBoundsReuse.lossless_widen
#print axioms CoreByteBoundsReuse.copied_edge_lookup
#print axioms CoreByteBoundsReuse.reuse_true_guard
