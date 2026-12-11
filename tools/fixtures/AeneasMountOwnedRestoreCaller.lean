import MountRestoreOwnedSource
import MountRestoreScalarLeaves

set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std AeneasScalar TodoMvcModel
namespace AeneasCallsArtifact

theorem mount_restore_loop_from_new_model (model : TodoMvcModel.todo.Model) (nextId : U32)
    (rows : alloc.vec.Vec TodoMvcModel.todo.SavedTask)
    (initial : TodoMvcModel.todo.new_model = .ok model) :
    evalCalls calls [encodeRecord1 model, .uint nextId, encodeVector (.record 5) encodeRecord5 rows,
      encodeRecord1 model, .uint 0#u32, .uint 0#u32] [] program12 =
      (do return encodeRecord1 (← TodoMvcModel.todo.restore_loop model nextId rows model 0#u32 0#u32)) :=
  mount_restore_owned_loop_source model nextId rows model 0#u32 0#u32
    (restore_owned_initial_dense_rank model initial)

#print axioms mount_restore_loop_from_new_model

-- Only the frozen #1 restore caller delegates to these owned bodies.
noncomputable def mountRestoreOwnedBodies : CallResolver
  | "TodoMvcModel.todo.snapshot_version", arguments => evalCalls calls arguments [] program11
  | "TodoMvcModel.todo.new_model", arguments => evalCalls calls arguments [] program2
  | "TodoMvcModel.todo.restore_loop", arguments => evalCalls calls arguments [] program12
  | _, _ => .fail .undef

theorem mount_restore_from_owned_snapshot (saved : todo.Snapshot) :
    evalCalls mountRestoreOwnedBodies [encodeRecord4 saved] [] program1 =
      (do return encodeRecord1 (← todo.restore saved)) := by
  have init : todo.new_model = .ok ⟨alloc.vec.Vec.new todo.Task, 1#u32, .All⟩ := rfl
  have loopExpanded := mount_restore_loop_from_new_model _ saved.next_id saved.tasks init
  simp [encodeRecord1, encodeVector, enum_observe0_0, alloc.vec.Vec.new,
    bind_tc_eq, pure_tc_eq] at loopExpanded
  have zeroEncoding : U32.ofNatCore 0 (by decide) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  conv_rhs => rw [todo.restore.eq_def]
  simp [program1, mountRestoreOwnedBodies, zeroEncoding, source_eq11, source_eq2, init,
    todo.snapshot_version.eq_def, evalCalls, evalArguments, evalExpr, equalValues,
    evalCondition, bne, Bool.beq_eq_decide_eq, pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq,
    encodeRecord4, encodeRecord1, enum_observe0_0, Aeneas.Std.bind_ok, encodeVector,
    alloc.vec.Vec.from_val, List.map_nil, List.length_nil, List.length_cons, List.nil_append,
    Nat.reduceAdd]
  erw [loopExpanded]

#print axioms mount_restore_from_owned_snapshot
end AeneasCallsArtifact
