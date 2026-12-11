import TodoDom
import RemoveFresh
import AeneasVectorRemove
import AeneasVectorRemoveBinding

namespace AeneasVectorRemoveBindingChecks
open Lean Meta Elab Command Aeneas.Std AeneasVectorRemoveBinding

private def rejects (reason : String) (check : MetaM Call) : MetaM Unit := do
  let failure ←
    try
      let _ ← check
      pure none
    catch e =>
      pure (some (← e.toMessageData.toString))
  unless (failure.map (·.contains reason)).getD false do
    throwError "expected matcher refusal: {reason}; received: {failure}"

private def exactCall (target : Name) (body : Expr) : MetaM Expr :=
  match body.find? (·.isAppOfArity target 4) with
  | some call => pure call
  | none => throwError "retained source has no exact Vec::remove site"

private def checkFresh : MetaM Unit := do
  let .defnInfo decl ← getConstInfo `RemoveSource.remove_at | throwError "expected fresh source"
  let foreign := `RemoveSource.alloc.vec.Vec.remove
  lambdaTelescope decl.value fun parameters body => do
    let #[receiver, index] := parameters | throwError "expected original parameters"
    let call ← exactCall foreign body
    let expected : Call := ⟨mkConst `RemoveSource.Entry, receiver, index⟩
    let checked ← checkCall foreign expected call
    unless checked.receiver == receiver && checked.index == index do
      throwError "binding discarded the original receiver or full-width index"
    let arguments := call.getAppArgs
    let changed := fun index value => mkAppN call.getAppFn (arguments.set! index value)
    rejects "Global allocator" (checkCall foreign expected (changed 1 (mkConst ``Unit)))
    rejects "row type differs" (checkCall foreign expected (changed 0 (mkConst ``Bool)))
    rejects "receiver differs" (checkCall foreign expected (changed 2 index))
    rejects "index differs" (checkCall foreign expected (changed 3 receiver))
    rejects "expected exact Vec::remove application"
      (checkCall `TodoMvcModel.alloc.vec.Vec.remove expected call)

private def checkBrowser : MetaM Unit := do
  let .defnInfo decl ← getConstInfo `TodoMvcModel.unmount_loop.body
    | throwError "expected original unmount loop body"
  let foreign := `TodoMvcModel.alloc.vec.Vec.remove
  lambdaTelescope decl.value fun parameters body => do
    let #[app] := parameters | throwError "expected original App parameter"
    let call ← exactCall foreign body
    let expected : Call := ⟨mkConst `TodoMvcModel.js_dom.Listener,
      mkApp (mkConst `TodoMvcModel.App.listeners) app, call.getAppArgs[3]!⟩
    let _ ← checkCall foreign expected call

run_cmd liftTermElabM do
  checkFresh
  checkBrowser
  logInfo "Checked two canonical opaque Vec::remove sites and five expression refusals"

end AeneasVectorRemoveBindingChecks
