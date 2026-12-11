import AeneasMountOwnedSave

-- The pre-write capacity receipt cannot justify a different capture.
set_option Aeneas.customDoElab false

open Aeneas Aeneas.Std AeneasScalar TodoMvcModel AeneasCallsArtifact
theorem forged_capture (width : System.Platform.numBits = 64) (before after : App)
    (dense : before.model.tasks.val.length ≤ U32.max) :
    evalCalls ownedSaveCalls [encodeRecord0 after, Value.boolean true] [] program5 =
      (do return Value.unit (← apply after true)) := by
  exact owned_save_supplies_snapshot_capacity width after dense
