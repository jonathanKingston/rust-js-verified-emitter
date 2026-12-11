import TodoDom
import CoreOptionalU32

namespace AeneasTodoEditingOption
open Aeneas.Std

def toCore (value : Option U32) : Option UInt32 :=
  value.map (fun id => UInt32.ofBitVec id.bv)

def fromCore (value : Option UInt32) : Option U32 :=
  value.map (fun id => ⟨id.toBitVec⟩)

theorem fromCore_toCore (value : Option U32) : fromCore (toCore value) = value := by
  cases value with
  | none => rfl
  | some id => cases id; rfl

theorem toCore_fromCore (value : Option UInt32) : toCore (fromCore value) = value := by
  cases value with
  | none => rfl
  | some id => cases id; rfl

def encode (value : Option U32) : CoreOptionalU32.Public :=
  CoreOptionalU32.materialize (CoreOptionalU32.encode (toCore value))

def decode (encoded : CoreOptionalU32.Public) : Option (Option U32) :=
  (CoreOptionalU32.decode encoded).map fromCore

theorem decode_editing (app : TodoMvcModel.App) :
    decode (encode app.editing) = some app.editing := by
  unfold decode encode
  rw [CoreOptionalU32.decode_materialized]
  exact congrArg some (fromCore_toCore app.editing)

theorem none_is_null : encode none = .null := rfl

theorem zero_is_present : encode (some 0#u32) = .object [("value", 0)] := rfl

theorem maximum_is_exact : encode (some 4294967295#u32) = .object [("value", 4294967295)] := rfl

theorem wrong_field_refused : decode (.object [("id", 0)]) = none := rfl

theorem extra_field_refused : decode (.object [("value", 0), ("other", 1)]) = none := rfl

#print axioms fromCore_toCore
#print axioms toCore_fromCore
#print axioms decode_editing
#print axioms none_is_null
#print axioms zero_is_present
#print axioms maximum_is_exact
#print axioms wrong_field_refused
#print axioms extra_field_refused
end AeneasTodoEditingOption
