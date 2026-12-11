import MountSnapshotOwnedSource
import MountViewOwnedSource
import AeneasTodoOwnedCopyLoops

set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std AeneasScalar TodoMvcModel
namespace AeneasCallsArtifact

-- These programs come from the retained TodoDomLinked certificate. The loop
-- proof modules check the same programs before these caller proofs run.
noncomputable def ownedLoopBodies : CallResolver
  | "TodoMvcModel.todo.snapshot_loop", arguments => evalCalls calls arguments [] program20
  | "TodoMvcModel.todo.view_loop", arguments => evalCalls calls arguments [] program31
  | "TodoMvcModel.todo.snapshot_version", arguments => evalCalls calls arguments [] program11
  | _, _ => .fail .undef

private theorem zeroWord : U32.ofNatCore 0 (by decide) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  scalar_tac

private theorem oneWord : U32.ofNatCore 1 (by decide) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem owned_snapshot_from_empty (model : todo.Model) (width : System.Platform.numBits = 64)
    (dense : model.tasks.val.length ≤ U32.max) :
    evalCalls ownedLoopBodies [encodeRecord1 model] [] program17 =
      (do return encodeRecord4 (← todo.snapshot model)) := by
  have closed := source_eq20_owned model (alloc.vec.Vec.new todo.SavedTask) 0#u32
    width dense AeneasTodoOwnedCopyLoops.empty_initial_rows
  simp only [alloc.vec.Vec.new, encodeVector, alloc.vec.Vec.from_val,
    List.map_nil] at closed
  conv_rhs => rw [todo.snapshot.eq_def]
  simp [program17, program11, evalCalls, evalArguments, evalExpr, ownedLoopBodies, zeroWord,
    todo.snapshot_version.eq_def, bind_tc_eq, pure_tc_eq, Aeneas.Std.bind_assoc]
  rw [closed]
  simp only [bind_tc_eq, pure_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
  congr 1
  funext result
  rcases result with ⟨nextId, tasks⟩
  simp [encodeRecord7, encodeRecord4, Aeneas.Std.uncurry, oneWord, bind_ok]

theorem owned_view_from_empty (model : todo.Model) (width : System.Platform.numBits = 64)
    (dense : model.tasks.val.length ≤ U32.max) :
    evalCalls ownedLoopBodies [encodeRecord1 model] [] program21 =
      (do return encodeRecord8 (← todo.view model)) := by
  have closed := source_eq31_owned model (alloc.vec.Vec.new todo.Task) 0#u32 0#u32
    width dense AeneasTodoOwnedCopyLoops.empty_initial_rows
  simp only [alloc.vec.Vec.new, encodeVector, alloc.vec.Vec.from_val,
    List.map_nil] at closed
  conv_rhs => rw [todo.view.eq_def]
  simp [program21, evalCalls, evalArguments, evalExpr, ownedLoopBodies, zeroWord,
    bind_tc_eq, pure_tc_eq, Aeneas.Std.bind_assoc]
  rw [closed]
  simp only [bind_tc_eq, pure_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
  congr 1
  funext result
  rcases result with ⟨filter, rows, total, active⟩
  simp [encodeRecord11, encodeRecord10, encodeRecord9, encodeRecord8, Aeneas.Std.uncurry, bind_ok]

#print axioms owned_snapshot_from_empty
#print axioms owned_view_from_empty
end AeneasCallsArtifact
