import AeneasTodoOwnedCopyEntrypoints
import ReplaySource5

-- ReplaySource5 is the exact original apply module from the staged certificate.

set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace AeneasCallsArtifact
open Aeneas Aeneas.Std AeneasScalar TodoMvcModel

-- The pure source cut replaces only the private owned snapshot producer. A
-- caller with live getters needs its independently checked capture schedule.
noncomputable def ownedSaveCalls : CallResolver := fun callee arguments =>
  if callee = "TodoMvcModel.todo.snapshot" then evalCalls ownedLoopBodies arguments [] program17
  else calls callee arguments

theorem owned_save_supplies_snapshot_capacity
    (width : System.Platform.numBits = 64) (app : App)
    (dense : app.model.tasks.val.length ≤ U32.max) :
    evalCalls ownedSaveCalls [encodeRecord0 app, Value.boolean true] [] program5 =
      (do return Value.unit (← apply app true)) := by
  have frozenCall : calls "TodoMvcModel.todo.snapshot" [encodeRecord1 app.model] =
      (do return encodeRecord4 (← todo.snapshot app.model)) := by
    simp only [calls_lookup39, callDecoder39, encodeRecord1, decodePrivateVectorRecord2_roundtrip,
      decodePrivateEnum0_roundtrip]
  have snapshot := (owned_snapshot_from_empty app.model width dense).trans frozenCall.symm
  rw [← source_eq5 app true]
  simp [program5, evalCalls, evalArguments, evalExpr, evalCondition, encodeRecord0, Option.bind, ownedSaveCalls,
    snapshot]

theorem mount_no_save_ignores_owned_snapshot (app : App) :
    evalCalls ownedSaveCalls [encodeRecord0 app, Value.boolean false] [] program5 =
      evalCalls calls [encodeRecord0 app, Value.boolean false] [] program5 := by
  simp [program5, evalCalls, evalArguments, evalExpr, evalCondition, encodeRecord0, Option.bind, ownedSaveCalls]

#print axioms owned_save_supplies_snapshot_capacity
#print axioms mount_no_save_ignores_owned_snapshot
end AeneasCallsArtifact
