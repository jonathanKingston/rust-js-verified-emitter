import Std
/- Read-only byte-view and bounds model for the scanner primitives.
   This is not an actual Rust/Charon/Core/Oxc or native-JS preservation proof. -/
namespace CoreByteSlices
abbrev Byte := Fin 256
structure View where
  bytes : List Byte
  bounded : bytes.length < 4294967296

def share (view : View) := view
def read (view : View) (index : Nat) : Except Unit Byte :=
  if h : index < view.bytes.length then .ok view.bytes[index] else .error ()

theorem share_length (view : View) : (share view).bytes.length = view.bytes.length := rfl
theorem share_read (view : View) (index : Nat) : read (share view) index = read view index := rfl
theorem read_in_bounds (view : View) (index : Nat) (h : index < view.bytes.length) :
    read view index = .ok view.bytes[index] := by simp [read, h]
theorem read_out_of_bounds (view : View) (index : Nat) (h : view.bytes.length ≤ index) :
    read view index = .error () := by simp [read, Nat.not_lt.mpr h]
theorem valid_index_fits_u32 (view : View) (index : Nat) (h : index < view.bytes.length) :
    index < 4294967296 := Nat.lt_trans h view.bounded

-- Pure branch/result facts only. Native evaluation order/conversion and the
-- validator's production of these premises remain separate open bridges.
def guardedLookup (length index : Nat) (convert : Nat → Nat) (get : Nat → α) : Except Unit α :=
  if index < length then .ok (get (convert index)) else .error ()
theorem rejected_index_independent_of_conversion (length index : Nat) (h : length ≤ index)
    (convert : Nat → Nat) (get : Nat → α) :
    guardedLookup length index convert get = .error () := by
  simp [guardedLookup, Nat.not_lt.mpr h]
theorem accepted_identity_conversion (length index : Nat) (h : index < length)
    (convert : Nat → Nat) (same : convert index = index) (get : Nat → α) :
    guardedLookup length index convert get = .ok (get index) := by
  simp [guardedLookup, h, same]
end CoreByteSlices
#print axioms CoreByteSlices.share_length
#print axioms CoreByteSlices.share_read
#print axioms CoreByteSlices.read_in_bounds
#print axioms CoreByteSlices.read_out_of_bounds
#print axioms CoreByteSlices.valid_index_fits_u32
#print axioms CoreByteSlices.rejected_index_independent_of_conversion
#print axioms CoreByteSlices.accepted_identity_conversion
