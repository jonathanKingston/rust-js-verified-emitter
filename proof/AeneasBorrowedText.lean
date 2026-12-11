import Aeneas

namespace AeneasBorrowedText
open Aeneas.Std

def bytes (view : Str) : ByteArray :=
  ⟨view.val.toArray.map (fun byte => UInt8.ofNat byte.val)⟩

def decode (view : Str) : Option String :=
  String.fromUTF8? (bytes view)

theorem decode_exact {view : Str} {text : String} (h : decode view = some text) :
    text.toByteArray = bytes view := by
  unfold decode String.fromUTF8? at h
  split at h
  · cases h
    rfl
  · contradiction

theorem decode_refuses_invalid {view : Str} (h : ¬ (bytes view).IsValidUTF8) :
    decode view = none := by
  simp [decode, String.fromUTF8?, h]

theorem toStr_values (text : String) (bound : text.toByteArray.size ≤ U32.max) :
    (Slice.val (Aeneas.Std.toStr text bound)).map (fun byte => byte.val) =
      text.toByteArray.toList.map UInt8.toNat := by
  rw [Aeneas.Std.toStr, Slice.from_val, List.map_map]
  rfl

end AeneasBorrowedText

#print axioms AeneasBorrowedText.decode_exact
#print axioms AeneasBorrowedText.decode_refuses_invalid
#print axioms AeneasBorrowedText.toStr_values
