import AeneasCapturedIndex
import AeneasTodoIndexedRemovalSource
import AeneasLiveTitleEditWitness

set_option Aeneas.customDoElab false

namespace AeneasTodoLiveTitleEdit
open Aeneas.Std TodoMvcModel

private abbrev EditState := todo.Model × U32
private abbrev EditResult := Bool × alloc.vec.Vec todo.Task × U32 × todo.Filter
private abbrev EditStep := ControlFlow EditState EditResult

private def readRow (items : alloc.vec.Vec α) (index : Usize) : Result α :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) items index

private theorem readRow_list (items : alloc.vec.Vec α) (index : Usize) :
    readRow items index =
      (match items.val[index.val]? with | none => .fail .arrayOutOfBounds | some row => .ok row) := by
  rw [readRow, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  rfl

private theorem read_then_set_same (items : alloc.vec.Vec α) (index : Usize) (row : α)
    (read : readRow items index = .ok row) : items.set index row = items := by
  rw [readRow_list] at read
  cases selected : items.val[index.val]? with
  | none => simp [selected] at read
  | some original =>
    have same : original = row := by simpa [selected] using read
    subst row
    obtain ⟨inside, agrees⟩ := List.getElem_of_getElem? selected
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set, alloc.vec.Vec.from_val]
    rw [← agrees, List.set_getElem_self inside]

private def titleOwned : Str → Result String := alloc.string.String.Insts.CoreConvertFromShared0Str.from

-- A pure writeback to the unchanged row is an identity. No replacement is
-- necessary in the first-order mismatch continuation.
def firstOrderStep (wanted : U32) (title : Str) (model : todo.Model) (cursor : U32) : Result EditStep :=
  let index := AeneasTodoIndexedRemovalSource.widened cursor
  if index < model.tasks.len then
    Aeneas.Std.bind (readRow model.tasks index) fun row =>
      if row.id = wanted then
        Aeneas.Std.bind (titleOwned title) fun owned =>
          .ok (.done (true, model.tasks.set index { row with title := owned }, model.next_id, model.filter))
      else Aeneas.Std.bind (cursor + 1#u32) fun next => .ok (.cont (model, next))
  else .ok (.done (false, model.tasks, model.next_id, model.filter))

theorem original_step (wanted : U32) (title : Str) (model : todo.Model) (cursor : U32) :
    todo.edit_loop.body wanted title model cursor = firstOrderStep wanted title model cursor := by
  rw [todo.edit_loop.body.eq_def]
  simp only [firstOrderStep, AeneasTodoIndexedRemovalSource.widened, lift, bind_ok,
    AeneasCapturedIndex.eliminate_closure]
  let index : Usize := UScalar.cast .Usize cursor
  change (if index < model.tasks.len then _ else _) = (if index < model.tasks.len then _ else _)
  by_cases inside : index < model.tasks.len
  · rw [ite_eq_left inside, ite_eq_left inside]
    change Aeneas.Std.bind (readRow model.tasks index) _ = Aeneas.Std.bind (readRow model.tasks index) _
    cases selected : model.tasks.val[index.val]? with
    | none => simp only [readRow_list, selected, bind_fail]
    | some task =>
      have read : readRow model.tasks index = .ok task := by simp only [readRow_list, selected]
      simp only [read, bind_ok]
      by_cases same : task.id = wanted
      · simp only [same, ite_true, titleOwned]
      · have noChange := read_then_set_same model.tasks (UScalar.cast .Usize cursor) task read
        simp only [same, ite_false, noChange]
  · rw [ite_eq_right inside, ite_eq_right inside]

private def firstOrderLoop (model : todo.Model) (id : U32) (title : Str) (index : U32) : Result EditResult :=
  loop (fun (state : EditState) => firstOrderStep id title state.1 state.2) (model, index)

theorem original_loop (model : todo.Model) (id : U32) (title : Str) (index : U32) :
    todo.edit_loop model id title index = firstOrderLoop model id title index := by
  rw [todo.edit_loop.eq_def, firstOrderLoop]
  have body : (fun (state : EditState) => todo.edit_loop.body id title state.1 state.2) =
      (fun state => firstOrderStep id title state.1 state.2) :=
    funext fun state => original_step id title state.1 state.2
  change loop (fun (state : EditState) => todo.edit_loop.body id title state.1 state.2) (model, index) = _
  rw [body]

noncomputable def firstOrderEdit (model : todo.Model) (id : U32) (input : Str) : Result (Bool × todo.Model) :=
  Aeneas.Std.bind (core.str.Str.trim input) fun title =>
    Aeneas.Std.bind (core.str.Str.is_empty title) fun empty =>
      if empty then todo.remove model id
      else Aeneas.Std.bind (firstOrderLoop model id title 0#u32)
        (Aeneas.Std.uncurry fun changed => Aeneas.Std.uncurry fun tasks =>
          Aeneas.Std.uncurry fun next_id filter => .ok (changed, { tasks, next_id, filter }))

theorem original_edit (model : todo.Model) (id : U32) (input : Str) :
    todo.edit model id input = firstOrderEdit model id input := by
  rw [todo.edit.eq_def]
  simp only [firstOrderEdit, original_loop]

theorem empty_title_uses_original_removal (model : todo.Model) (id : U32) (input title : Str)
    (trimmed : core.str.Str.trim input = .ok title) (empty : core.str.Str.is_empty title = .ok true) :
    todo.edit model id input = todo.remove model id := by
  rw [original_edit]
  simp [firstOrderEdit, trimmed, empty]

theorem matching_conversion_failure_precedes_write (model : todo.Model) (id cursor : U32)
    (title : Str) (task : todo.Task) (error : Error)
    (inside : AeneasTodoIndexedRemovalSource.widened cursor < model.tasks.len)
    (loaded : readRow model.tasks (AeneasTodoIndexedRemovalSource.widened cursor) = .ok task)
    (same : task.id = id) (failed : titleOwned title = .fail error) :
    firstOrderStep id title model cursor = .fail error := by
  simp [firstOrderStep, inside, loaded, same, failed]

theorem mismatch_only_checks_increment (model : todo.Model) (id cursor : U32)
    (title : Str) (task : todo.Task)
    (inside : AeneasTodoIndexedRemovalSource.widened cursor < model.tasks.len)
    (loaded : readRow model.tasks (AeneasTodoIndexedRemovalSource.widened cursor) = .ok task)
    (different : task.id ≠ id) :
    firstOrderStep id title model cursor = Aeneas.Std.bind (cursor + 1#u32) (fun next => .ok (.cont (model, next))) := by
  simp [firstOrderStep, inside, loaded, different]

open Lean Elab Command in
run_cmd do
  let checked ← liftTermElabM <| AeneasLiveTitleEditWitness.check
    `TodoDomLinked ``todo.edit ``todo.edit_loop ``todo.edit_loop.body ``todo.remove
    ``todo.Model ``todo.Task `tasks `id `title
    ``core.str.Str.trim ``core.str.Str.is_empty ``alloc.string.String.Insts.CoreConvertFromShared0Str.from
  let roles := checked.compress
  let serializedPrefix := (roles.dropEnd 1).toString ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `rolePrefix) : String := $(quote serializedPrefix)))
  liftIO <| IO.FS.writeFile "roles.json" (roles ++ "\n")
  logInfo "Checked original title-edit writeback and the no-write mismatch continuation"

def witnessParts (artifacts : String) : String × String × String :=
  (rolePrefix, artifacts, "}\n")

#print axioms original_step
#print axioms original_loop
#print axioms original_edit
#print axioms empty_title_uses_original_removal
#print axioms matching_conversion_failure_precedes_write
#print axioms mismatch_only_checks_increment

end AeneasTodoLiveTitleEdit
