import Linkage.Funs
import TodoDom
import AeneasBorrowedText

set_option Aeneas.customDoElab false

namespace AeneasTodoStdlibLinkage
open Aeneas.Std TodoMvcModel

private def invalid : Str := Slice.from [255#u8] (by scalar_tac)

theorem linked_copy_refuses_invalid_utf8 :
    LinkageProbe.owned_copy invalid = .fail .undef := by
  rw [LinkageProbe.owned_copy.eq_def]
  change AeneasBorrowedText.toOwned invalid = .fail .undef
  have bad : ¬ (AeneasBorrowedText.bytes invalid).IsValidUTF8 := by decide +kernel
  simp [AeneasBorrowedText.toOwned, AeneasBorrowedText.decode_refuses_invalid bad]

theorem linked_copy_preserves_unicode_and_nul :
    LinkageProbe.owned_copy (toStr "é\x00🦀") = .ok "é\x00🦀" := by
  rw [LinkageProbe.owned_copy.eq_def]
  change AeneasBorrowedText.toOwned (toStr "é\x00🦀") = .ok "é\x00🦀"
  have bytes : AeneasBorrowedText.decode (toStr "é\x00🦀") = some "é\x00🦀" := by decide +kernel
  simp [AeneasBorrowedText.toOwned, bytes]

theorem set_all_step_uses_linked_mutable_index (completed : Bool) (model : todo.Model)
    (changed : Bool) (i : U32)
    (inside : (UScalar.cast .Usize i).val < model.tasks.val.length) :
    todo.set_all_loop.body completed model changed i =
      let index := UScalar.cast .Usize i
      let row := model.tasks.val[index.val]'inside
      Aeneas.Std.bind (i + 1#u32) (fun next =>
        .ok (.cont ({ model with tasks := model.tasks.set index { row with done := completed } },
          changed || (row.done != completed), next))) := by
  let index := UScalar.cast .Usize i
  let row := model.tasks.val[index.val]'inside
  have inBounds : UScalar.cast .Usize i < alloc.vec.Vec.len model.tasks := by
    change (UScalar.cast .Usize i).val < (alloc.vec.Vec.len model.tasks).val
    rw [alloc.vec.Vec.len_val]
    exact inside
  have read : alloc.vec.Vec.index_usize model.tasks (UScalar.cast .Usize i) = .ok row := by
    have lookup : model.tasks.val[(UScalar.cast .Usize i).val]? = some row := List.getElem?_eq_getElem inside
    rw [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, lookup]
  rw [todo.set_all_loop.body.eq_def]
  simp only [lift, bind_tc_eq, bind_ok, inBounds, ite_true, alloc.vec.Vec.index_mut_slice_index,
    alloc.vec.Vec.index_mut_usize, read, Aeneas.Std.uncurry]
  change _ = Aeneas.Std.bind (i + 1#u32) (fun next =>
    Result.ok (ControlFlow.cont ({ model with tasks := model.tasks.set (UScalar.cast .Usize i) { row with done := completed } },
      changed || (row.done != completed), next)))
  cases h : row.done <;> cases completed <;> cases changed <;> simp [*, bind_ok]

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    let method := `alloc.string.String.Insts.CoreConvertFromShared0Str.from
    let env ← getEnv
    for decl in [method, `alloc.string.String.as_str] do
      let some owner := env.getModuleIdxFor? decl | throwError "expected imported external owner"
      unless env.header.moduleNames[owner.toNat]? == some `Linkage.FunsExternal do
        throwError "unexpected split-file owner for {decl}"
    let .defnInfo bound ← getConstInfo method | throwError "expected approved copied-text binding"
    unless bound.value == mkConst ``AeneasBorrowedText.toOwned do
      throwError "copied-text binding lost its exact approved definition"
    let .axiomInfo _ ← getConstInfo `alloc.string.String.as_str
      | throwError "expected the original opaque owned view declaration"
    let some source := (← getConstInfo `TodoMvcModel.todo.set_all_loop.body).value?
      | throwError "expected retained set_all body"
    let task := mkConst `TodoMvcModel.todo.Task
    let pinned := mkApp (mkConst ``core.slice.index.SliceIndexUsizeSlice [.zero]) task
    unless (source.find? fun e => e.isAppOfArity ``alloc.vec.Vec.index_mut 6 &&
        e.getAppArgs[0]! == task && e.getAppArgs[3]! == pinned).isSome do
      throwError "expected retained mutable index against the registered usize instance"
    logInfo "Verified the exact split-file text binding and the retained set_all mutable index"

#print axioms linked_copy_refuses_invalid_utf8
#print axioms linked_copy_preserves_unicode_and_nul
#print axioms set_all_step_uses_linked_mutable_index

end AeneasTodoStdlibLinkage
