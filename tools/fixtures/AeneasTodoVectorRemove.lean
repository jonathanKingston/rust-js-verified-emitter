import TodoDom
import RemoveFresh
import CoreVectorIndex
import CoreHostCall

set_option Aeneas.customDoElab false

namespace AeneasTodoVectorRemove
open Aeneas.Std

private def remainder (values : List α) (index : Nat) : List α :=
  values.take index ++ values.drop (index + 1)

private theorem remainder_fits (values : List α) (index : Nat) :
    (remainder values index).length ≤ values.length := by
  simp only [remainder, List.length_append, List.length_take, List.length_drop]
  omega

-- An observation of the returned value and ordered remainder. The original
-- mutable allocation and its host effects belong to the source premise.
def removal (before : alloc.vec.Vec α) (index : Usize) : Option (α × alloc.vec.Vec α) :=
  (CoreVectorIndex.read before.val index.val).map fun value =>
    (value, alloc.vec.Vec.from (remainder before.val index.val)
      ((remainder_fits _ _).trans before.property))

theorem out_of_bounds_refuses (before : alloc.vec.Vec α) (index : Usize)
    (outside : before.val.length ≤ index.val) : removal before index = none := by
  simp [removal, CoreVectorIndex.out_of_bounds_refuses _ _ outside]

theorem full_width_refusal (before : alloc.vec.Vec α) (index : Usize)
    (wide : index.val = 9007199254740993) (small : before.val.length ≤ 4294967295) :
    removal before index = none := by
  apply out_of_bounds_refuses
  rw [wide]
  exact small.trans (by decide)

theorem exact_element_and_shift (before after : alloc.vec.Vec α) (index : Usize) (removed : α)
    (inside : index.val < before.val.length)
    (observed : removal before index = some (removed, after)) :
    removed = before.val[index.val]'inside ∧
    after.val = before.val.take index.val ++ before.val.drop (index.val + 1) ∧
    after.val.length = before.val.length - 1 ∧
    (before.val.drop (index.val + 1)).length = before.val.length - index.val - 1 := by
  unfold removal at observed
  rw [CoreVectorIndex.in_bounds_reads_value _ _ inside] at observed
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at observed
  rcases observed with ⟨rfl, rfl⟩
  refine ⟨rfl, alloc.vec.Vec.from_val _ _, ?_, ?_⟩
  · simp only [alloc.vec.Vec.from_val, remainder, List.length_append, List.length_take, List.length_drop]
    omega
  · simp only [List.length_drop]
    omega

theorem removed_matches_pinned_lookup (before after : alloc.vec.Vec α) (index : Usize) (removed : α)
    (inside : index.val < before.val.length)
    (observed : removal before index = some (removed, after)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) before index = .ok removed := by
  have element := (exact_element_and_shift before after index removed inside observed).1
  rw [alloc.vec.Vec.index_slice_index, element]
  simp [alloc.vec.Vec.index_usize, inside]

theorem controlled_consumer_failure_keeps_shift (before after : alloc.vec.Vec α) (index : Usize)
    (removed : α) (consume : α → alloc.vec.Vec α → Except ε Unit) (error : ε)
    (observed : removal before index = some (removed, after))
    (failed : consume removed after = .error error) :
    (removal before index).map (fun (entry, updated) =>
      CoreHostCall.step (fun _ => updated) (fun state => (consume entry state, state))
        (fun _ state => ((), state)) before) = some (.error error, after) := by
  simp [observed, CoreHostCall.step, failed]

theorem fresh_remove_source (before after : alloc.vec.Vec RemoveSource.Entry) (index : Usize)
    (removed : RemoveSource.Entry)
    (observed : removal before index = some (removed, after))
    (agrees : RemoveSource.alloc.vec.Vec.remove alloc.alloc.Global before index = .ok (removed, after)) :
    RemoveSource.remove_at before index = .ok (removed, after) ∧
      removal before index = some (removed, after) := by
  exact ⟨by simpa only [RemoveSource.remove_at.eq_def] using agrees, observed⟩

open TodoMvcModel

theorem unmount_nonempty_call_order (app : App)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners) :
    unmount_loop.body app =
      Aeneas.Std.bind (TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize)
        (Aeneas.Std.uncurry fun listener remaining =>
          Aeneas.Std.bind (js_dom.Listener.remove listener)
            (fun _ => .ok (.cont { app with listeners := remaining }))) := by
  rw [unmount_loop.body.eq_def]
  simp only [nonempty, ite_true]

theorem unmount_remove_failure_precedes_unlisten (app : App) (error : Error)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (failed : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize = .fail error) :
    unmount_loop.body app = .fail error := by
  rw [unmount_nonempty_call_order app nonempty, failed, bind_fail]

theorem unmount_uses_the_removed_listener (app : App) (listener : js_dom.Listener)
    (remaining : alloc.vec.Vec js_dom.Listener)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (agrees : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize = .ok (listener, remaining)) :
    unmount_loop.body app =
      Aeneas.Std.bind (js_dom.Listener.remove listener)
        (fun _ => .ok (.cont { app with listeners := remaining })) := by
  rw [unmount_nonempty_call_order app nonempty, agrees, bind_ok]
  rfl

theorem completed_task_uses_observed_shift (model : todo.Model) (changed : Bool) (i : U32)
    (selected removed : todo.Task) (after : alloc.vec.Vec todo.Task)
    (inside : UScalar.cast .Usize i < alloc.vec.Vec.len model.tasks)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.Task)
      model.tasks (UScalar.cast .Usize i) = .ok selected)
    (complete : selected.done = true)
    (agrees : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global model.tasks
      (UScalar.cast .Usize i) = .ok (removed, after)) :
    todo.clear_completed_loop.body model changed i = .ok (.cont ({ model with tasks := after }, true, i)) := by
  rw [todo.clear_completed_loop.body.eq_def]
  simp only [lift, bind_ok, inside, ite_true, read, complete, agrees, Aeneas.Std.uncurry]

theorem open_task_advances_without_removal (model : todo.Model) (changed : Bool) (i : U32) (selected : todo.Task)
    (inside : UScalar.cast .Usize i < alloc.vec.Vec.len model.tasks)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.Task)
      model.tasks (UScalar.cast .Usize i) = .ok selected)
    (active : selected.done = false) :
    todo.clear_completed_loop.body model changed i =
      Aeneas.Std.bind (i + 1#u32) (fun next => .ok (.cont (model, changed, next))) := by
  rw [todo.clear_completed_loop.body.eq_def]
  simp only [lift, bind_ok, inside, ite_true, read, active, Bool.false_eq_true, ite_false]

theorem click_cleanup_failure_precedes_apply (app : App) (event : js_dom.Event) (error : Error)
    (found : «matches» event (toStr ".clear-completed") = .ok true)
    (failed : todo.clear_completed app.model = .fail error) :
    click app event = .fail error := by
  rw [click.eq_def]
  simp only [found, bind_ok, ite_true, failed, bind_fail]

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    let removal := `TodoMvcModel.alloc.vec.Vec.remove
    let .axiomInfo _ ← getConstInfo removal | throwError "expected the retained opaque Vec::remove"
    unless (← getUnfoldEqnFor? removal (nonRec := true)).isNone do
      throwError "Vec::remove unexpectedly gained a checked source equation"
    for (caller, element) in [(`TodoMvcModel.unmount_loop.body, `TodoMvcModel.js_dom.Listener),
        (`TodoMvcModel.todo.clear_completed_loop.body, `TodoMvcModel.todo.Task),
        (`TodoMvcModel.todo.change_loop.body, `TodoMvcModel.todo.Task)] do
      let some source := (← getConstInfo caller).value? | throwError "expected original loop body"
      unless (source.find? (fun e => e.isAppOfArity removal 4 &&
          e.getAppArgs[0]! == mkConst element &&
          e.getAppArgs[1]! == mkConst ``Aeneas.Std.alloc.alloc.Global)).isSome do
        throwError "expected original nominal Vec::remove call"
    logInfo "Checked the retained Listener and Task calls to opaque Vec::remove"

#print axioms out_of_bounds_refuses
#print axioms full_width_refusal
#print axioms exact_element_and_shift
#print axioms removed_matches_pinned_lookup
#print axioms controlled_consumer_failure_keeps_shift
#print axioms fresh_remove_source
#print axioms unmount_nonempty_call_order
#print axioms unmount_remove_failure_precedes_unlisten
#print axioms unmount_uses_the_removed_listener
#print axioms completed_task_uses_observed_shift
#print axioms open_task_advances_without_removal
#print axioms click_cleanup_failure_precedes_apply

end AeneasTodoVectorRemove
