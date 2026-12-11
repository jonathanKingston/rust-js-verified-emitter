import AeneasTodoIndexedRemovalSource
set_option Aeneas.customDoElab false

namespace AeneasTodoIndexedRemovalControls
open Lean Meta Elab Command Aeneas.Std TodoMvcModel AeneasLiveIndexedRemovalWitness

private def foreign : Name := `TodoMvcModel.alloc.vec.Vec.remove

private noncomputable def scopedRemove (model : todo.Model) (cursor : U32) :
    Result (todo.Task × alloc.vec.Vec todo.Task) :=
  Aeneas.Std.bind (lift (UScalar.cast .Usize cursor)) fun index =>
    TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global model.tasks index

private noncomputable def wrongAllocator (model : todo.Model) (cursor : U32) :
    Result (todo.Task × alloc.vec.Vec todo.Task) :=
  Aeneas.Std.bind (lift (UScalar.cast .Usize cursor)) fun index =>
    TodoMvcModel.alloc.vec.Vec.remove Unit model.tasks index

private noncomputable def wrongCursor (model : todo.Model) (cursor : U32) :
    Result (todo.Task × alloc.vec.Vec todo.Task) :=
  Aeneas.Std.bind (lift (UScalar.cast .Usize cursor)) fun _ =>
    TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global model.tasks 0#usize

private noncomputable def duplicateRemoval (model : todo.Model) (cursor : U32) :
    Result (todo.Task × alloc.vec.Vec todo.Task) :=
  Aeneas.Std.bind (lift (UScalar.cast .Usize cursor)) fun index =>
    Aeneas.Std.bind (TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global model.tasks index) fun _ =>
      TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global model.tasks index

private def site (decl : Name) : MetaM Unit := do
  let .defnInfo defn ← getConstInfo decl | throwError "missing synthetic removal role control"
  lambdaTelescope defn.value fun args body => do
    let #[model, cursor] := args | throwError "wrong synthetic removal parameters"
    requireSingleSite foreign ``todo.Task (mkApp (mkConst ``todo.Model.tasks) model) cursor body

private def refuse (probe : MetaM Unit) (reason : String) : MetaM Unit := do
  let found ← try
    probe
    pure "accepted"
  catch error =>
    error.toMessageData.toString
  unless found == reason do throwError "expected indexed removal refusal {reason}; observed {found}"

private def roles (owner vector done chosenRemove : Name) : MetaM Unit := do
  let _ ← AeneasLiveIndexedRemovalWitness.check owner
    ``todo.Model ``todo.Task vector `id done foreign ``todo.change
    ⟨chosenRemove, ``todo.change_loop, ``todo.change_loop.body⟩
    ⟨``todo.clear_completed, ``todo.clear_completed_loop, ``todo.clear_completed_loop.body⟩

run_cmd liftTermElabM do
  site ``scopedRemove
  refuse (site ``wrongAllocator) "Vec::remove requires the Global allocator"
  refuse (site ``wrongCursor) "Vec::remove index differs from the checked source"
  refuse (site ``duplicateRemoval) "indexed removal body requires exactly one original Vec::remove call"
  refuse (roles `Other `tasks `done ``todo.remove)
    "indexed removal declaration has a different source owner: TodoMvcModel.todo.Model"
  refuse (roles `TodoDomLinked `next_id `done ``todo.remove)
    "indexed removal field type differs from the original source role"
  refuse (roles `TodoDomLinked `tasks `id ``todo.remove)
    "indexed removal field type differs from the original source role"
  refuse (roles `TodoDomLinked `tasks `done ``todo.toggle)
    "remove must select the exact true specialization of change"
  logInfo "Accepted exact synthetic site and refused seven forged removal roles"

end AeneasTodoIndexedRemovalControls
