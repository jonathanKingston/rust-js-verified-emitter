import TodoCalleeAndBytes

set_option Aeneas.customDoElab false
set_option maxHeartbeats 4000000

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem todo_add_source_below_dense_limit (model : TodoCoreModel.Model) (input : Str)
    (fits : model.tasks.val.length < U32.max) :
    evalCalls calls [encodeRecord0 model, .str input] [] program0 =
      (do return encodeRecord2 (← TodoCoreModel.add model input)) := by
  have fitsNat : model.tasks.val.length < 4294967295 := by
    simpa only [U32.max_eq] using fits
  have push := fun item : TodoCoreModel.Task =>
    AeneasVectorAppend.push_bounded model.tasks item fits
  conv_rhs => rw [TodoCoreModel.add.eq_def]
  scalar_finish [program0,calls,evalCalls,evalArguments,evalExpr,equalValues,evalCondition,
    castValue,Aeneas.Std.lift,massert,bne,Bool.beq_eq_decide_eq,pure_tc_eq,bind_tc_eq,
    UScalar.eq_equiv_bv_eq,AeneasScalar.u32_cases,AeneasScalar.u8_cases,AeneasScalar.unit_eta,
    encodeRecord0,encodeRecord1,encodeRecord2,enum_observe0_0,enum_observe0_1,enum_observe0_2,
    evalText,TodoCoreModel.core.str.Str.trim,TodoCoreModel.core.str.Str.is_empty,
    TodoCoreModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    decodePrivateVectorRecord1_roundtrip,decodePrivateEnum0_roundtrip,evalVectorAppend,encodeVector,
    push,fitsNat,alloc.vec.Vec.from_val,List.map_append,List.map_cons,List.map_nil,
    List.length_append,List.length_nil,List.length_cons,List.nil_append,U32.max_eq,Nat.reduceLT,
    Nat.reduceAdd,Nat.zero_add,ne_self_iff_false,ite_false,ite_true,Aeneas.Std.uncurry,List.mapM,
    List.mapM.loop]

#print axioms todo_add_source_below_dense_limit

theorem todo_add_disagrees_at_dense_limit (tasks : alloc.vec.Vec TodoCoreModel.Task)
    (full : tasks.val.length = U32.max) (wide : U32.max < Usize.max)
    (input trimmed : Str) (title : String)
    (trimOk : AeneasBorrowedText.trim input = .ok trimmed)
    (nonempty : AeneasBorrowedText.isEmpty trimmed = .ok false)
    (owned : AeneasBorrowedText.toOwned trimmed = .ok title) :
    let model : TodoCoreModel.Model := ⟨tasks, 0#u32, .All⟩
    evalCalls calls [encodeRecord0 model, .str input] [] program0 ≠
      (do return encodeRecord2 (← TodoCoreModel.add model input)) := by
  let item : TodoCoreModel.Task := ⟨0#u32, false, title⟩
  have fullNat : tasks.val.length = 4294967295 := by simpa only [U32.max_eq] using full
  have nextFits : tasks.val.length + 1 ≤ Usize.max := by simpa [full] using wide
  let updated := alloc.vec.Vec.from (tasks.val ++ [item]) (by simpa using nextFits)
  have pushed : tasks.push ⟨0#u32, false, title⟩ = .ok updated := by
    change tasks.push item = .ok updated
    simp [alloc.vec.Vec.push, updated, nextFits, List.concat_eq_append]
  have incremented : (0#u32 + 1#u32 : Result U32) = .ok 1#u32 := rfl
  change evalCalls calls [encodeRecord0 ⟨tasks, 0#u32, .All⟩, .str input] [] program0 ≠
    (do return encodeRecord2 (← TodoCoreModel.add ⟨tasks, 0#u32, .All⟩ input))
  simp [program0, evalCalls, evalExpr, equalValues, evalCondition, evalText,
    evalVectorAppend, encodeVector, encodeRecord0, encodeRecord2, bind_tc_eq,
    pure_tc_eq, TodoCoreModel.add, TodoCoreModel.core.str.Str.trim,
    TodoCoreModel.core.str.Str.is_empty,
    TodoCoreModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    trimOk, nonempty, owned, fullNat, pushed, incremented, U32.max_eq]

#print axioms todo_add_disagrees_at_dense_limit
