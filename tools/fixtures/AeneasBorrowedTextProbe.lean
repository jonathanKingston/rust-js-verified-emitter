import Todo
open Aeneas.Std

theorem pinnedStrRepresentation : Str = Slice U8 := rfl

private def invalidView : Str :=
  Slice.from [U8.ofNatCore 255 (by decide)] (by scalar_tac)

theorem pinnedStrCanContainByteFF :
    ∃ view : Str, (Slice.val view).map (fun b => b.val) = [255] := by
  refine ⟨invalidView, ?_⟩
  have bytes : Slice.val invalidView = [U8.ofNatCore 255 (by decide)] := Slice.from_val _ _
  rw [bytes]
  rfl

#print axioms pinnedStrRepresentation
#print axioms pinnedStrCanContainByteFF
#print axioms TodoCoreModel.add
#print axioms TodoCoreModel.core.str.Str.trim
#print axioms TodoCoreModel.core.str.Str.is_empty
#print axioms TodoCoreModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from
run_cmd Lean.logInfo "TODO TEXT SOURCE CHECK COMPLETE"
