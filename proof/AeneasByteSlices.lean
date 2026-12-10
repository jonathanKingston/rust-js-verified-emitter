import AeneasScalar
import CoreByteSlices
/- Conditional representation facts only. A runtime width observation and source
   artifact hashes do not discharge `width` in the kernel. Source/TypeFact/Core/
   native-JS preservation and the extraction/module join remain open. -/
namespace AeneasByteSlices
open Aeneas Aeneas.Std

theorem u32_to_usize_preserves_nat64 (width : System.Platform.numBits = 64) (value : U32) :
    (UScalar.cast .Usize value).val = value.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits, width]
  decide

theorem bounded_view_length_fits_usize64 (width : System.Platform.numBits = 64)
    (view : CoreByteSlices.View) : view.bytes.length < 2 ^ UScalarTy.numBits .Usize := by
  simp only [UScalarTy.numBits, width]
  exact Nat.lt_trans view.bounded (by decide : 4294967296 < 2 ^ 64)

-- Reuse Slice.len_val, Slice.index_usize and CoreByteSlices' bounds-before-
-- conversion laws instead of counting duplicate copies as new source proofs.
end AeneasByteSlices
#print axioms AeneasByteSlices.u32_to_usize_preserves_nat64
#print axioms AeneasByteSlices.bounded_view_length_fits_usize64
