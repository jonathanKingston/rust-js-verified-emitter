import TodoDomLinked
import AeneasVectorAppend
import CoreVectorAppend

set_option Aeneas.customDoElab false

namespace AeneasTodoRestoreObservations
open Aeneas.Std TodoMvcModel

/-- The operations already supplied by the checked wire target. The three
    receiver types keep snapshot, array, and captured row identities distinct.
    The model does not resolve any of these operations by declaration name. -/
structure Operations (m : Type → Type) (Snapshot Rows Row : Type) where
  version : Snapshot → m U32
  nextId : Snapshot → m U32
  tasks : Snapshot → m Rows
  length : Rows → m Usize
  get : Rows → Usize → m Row
  indexFailure : m Row
  title : Row → m String
  id : Row → m U32
  completed : Row → m Bool
  liftSource : {α : Type} → Result α → m α
  append : alloc.vec.Vec todo.Task → todo.Task → m (alloc.vec.Vec todo.Task)

def checkedLookup [Monad m] (ops : Operations m snapshot rows row)
    (array : rows) (index : Usize) : m row := do
  let length ← ops.length array
  if index < length then ops.get array index else ops.indexFailure

private def continueAfterAppend [Monad m] (ops : Operations m snapshot rows row)
    (task : row) (current : todo.Model) (appended : alloc.vec.Vec todo.Task) (cursor : U32) :
    m (ControlFlow (todo.Model × U32 × U32) todo.Model) := do
  let previous ← ops.id task
  let cursor ← ops.liftSource (cursor + 1#u32)
  pure (.cont ({ current with tasks := appended }, cursor, previous))

/-- The retained LLBC schedule. The guard array is released at its last use.
    The lookup reads its own length and captures the row for all field reads.
    Source cleanup remains checked by the existing LLBC allocation-only drop
    and lifetime validators. It has no visible host effect in this schedule. -/
noncomputable def observedStep [Monad m] (ops : Operations m snapshot rows row)
    (saved : snapshot) (fallback current : todo.Model) (cursor previous : U32) :
    m (ControlFlow (todo.Model × U32 × U32) todo.Model) := do
  let index := UScalar.cast .Usize cursor
  let guardArray ← ops.tasks saved
  let length ← ops.length guardArray
  if index < length then
    let lookupArray ← ops.tasks saved
    let task ← checkedLookup ops lookupArray index
    let raw ← ops.title task
    let borrowed ← ops.liftSource (TodoMvcModel.alloc.string.String.as_str raw)
    let title ← ops.liftSource (TodoMvcModel.core.str.Str.trim borrowed)
    let increasing ← ops.id task
    if previous < increasing then
      let below ← ops.id task
      let nextId ← ops.nextId saved
      if below < nextId then
        let empty ← ops.liftSource (TodoMvcModel.core.str.Str.is_empty title)
        if empty then pure (.done fallback)
        else
          let id ← ops.id task
          let done ← ops.completed task
          let owned ← ops.liftSource
            (TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from title)
          let appended ← ops.append current.tasks ⟨id, done, owned⟩
          continueAfterAppend ops task current appended cursor
      else pure (.done fallback)
    else pure (.done fallback)
  else
    let nextId ← ops.nextId saved
    pure (.done { current with next_id := nextId })

abbrev Live (σ ε : Type) := ExceptT ε (StateM σ)

private theorem runBind (effect : Live σ ε α) (next : α → Live σ ε β) (state : σ) :
    (effect >>= next).run state =
      (match effect.run state with
      | (.error cause, observed) => (.error cause, observed)
      | (.ok value, observed) => (next value).run observed) := by
  change (match effect.run state with
    | (result, observed) => (ExceptT.bindCont next result).run observed) = _
  rcases effect.run state with ⟨_ | _, _⟩ <;> rfl

/-- The implementation of the checked index uses a fresh observation of the
    captured lookup array. Any getter failure leaves its updated world's
    state and original exception, before the bounds branch. -/
theorem live_lookup (ops : Operations (Live σ ε) snapshot rows row)
    (array : rows) (index : Usize) (state : σ) :
    (checkedLookup ops array index).run state =
      (match (ops.length array).run state with
      | (.error cause, observed) => (.error cause, observed)
      | (.ok length, observed) =>
        if index < length then (ops.get array index).run observed else ops.indexFailure.run observed) := by
  simp only [checkedLookup, runBind]
  rcases (ops.length array).run state with ⟨result, observed⟩
  cases result with
  | error => rfl
  | ok length => by_cases inside : index < length <;> simp [inside]

theorem post_append_id_failure_skips_increment
    (ops : Operations (Live σ ε) snapshot rows row) (task : row) (state observed : σ)
    (current : todo.Model) (appended : alloc.vec.Vec todo.Task) (cursor : U32)
    (cause : ε) (failed : (ops.id task).run state = (.error cause, observed)) :
    (continueAfterAppend ops task current appended cursor).run state = (.error cause, observed) := by
  simp only [continueAfterAppend, runBind, failed]

private def stable :
    Operations Result todo.Snapshot (alloc.vec.Vec todo.SavedTask) todo.SavedTask where
  version saved := .ok saved.version
  nextId saved := .ok saved.next_id
  tasks saved := .ok saved.tasks
  length rows := .ok rows.len
  get rows index := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.SavedTask) rows index
  indexFailure := .fail .panic
  title row := .ok row.title
  id row := .ok row.id
  completed row := .ok row.completed
  liftSource result := result
  append tasks row := tasks.push row

theorem stable_step (saved : todo.Snapshot) (fallback current : todo.Model) (cursor previous : U32) :
    observedStep stable saved fallback current cursor previous =
      todo.restore_loop.body fallback saved.next_id saved.tasks current cursor previous := by
  rw [todo.restore_loop.body.eq_def]
  simp only [observedStep, checkedLookup, continueAfterAppend, stable, lift, bind_tc_eq, pure_tc_eq, bind_ok]
  split <;> rfl

noncomputable def selectRestore [Monad m] (ops : Operations m snapshot rows row)
    (saved : snapshot) (loopFrom : todo.Model → m todo.Model) : m todo.Model := do
  let version ← ops.version saved
  let expected ← ops.liftSource todo.snapshot_version
  if version != expected then ops.liftSource todo.new_model
  else
    let nextId ← ops.nextId saved
    if nextId = 0#u32 then ops.liftSource todo.new_model
    else
      let fallback ← ops.liftSource todo.new_model
      loopFrom fallback

noncomputable def restoreStable (saved : todo.Snapshot) : Result todo.Model :=
  selectRestore stable saved fun fallback =>
    loop (fun (current, cursor, previous) => observedStep stable saved fallback current cursor previous)
      (fallback, 0#u32, 0#u32)

theorem stable_restore (saved : todo.Snapshot) : restoreStable saved = todo.restore saved := by
  have body (fallback : todo.Model) :
      (fun (state : todo.Model × U32 × U32) =>
        observedStep stable saved fallback state.1 state.2.1 state.2.2) =
      (fun state => todo.restore_loop.body fallback saved.next_id saved.tasks state.1 state.2.1 state.2.2) := by
    funext state
    exact stable_step saved fallback state.1 state.2.1 state.2.2
  rw [todo.restore.eq_def]
  simp only [restoreStable, selectRestore, stable, bind_tc_eq, bind_ok, todo.restore_loop.eq_def]
  congr 1
  funext version
  split
  · rfl
  · split
    · rfl
    · congr 1
      funext fallback
      exact congrFun (congrArg loop (body fallback)) (fallback, 0#u32, 0#u32)

/-- The original Some arm consumes the stable restore result. This equality
    uses the functional host premise for a stable borrowed Snapshot. The
    ordered live wire observations have a separate certificate. -/
theorem stable_mount_restore (saved : todo.Snapshot)
    (read : dom_read_json (toStr "todos-rust-llbc") = .ok (some saved)) :
    ∃ resume : todo.Model → Result App,
      mount = Aeneas.Std.bind (restoreStable saved) resume := by
  rw [stable_restore, mount.eq_def, read, bind_ok]
  refine ⟨?resume, ?same⟩
  case same => rfl

/-- The retained private owned-restore reachability proof supplies the bound.
    The concrete capacity operation agrees with pinned Vec.push there. -/
theorem stable_append (tasks : alloc.vec.Vec todo.Task) (row : todo.Task)
    (fits : tasks.val.length < U32.max) :
    ∃ result, stable.append tasks row = .ok result ∧
      CoreVectorAppend.append U32.max tasks.val row = some result.val := by
  rw [show stable.append tasks row = tasks.push row from rfl,
    AeneasVectorAppend.push_bounded _ _ fits, CoreVectorAppend.success_keeps_prefix_and_appends _ _ _ fits]
  refine ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val]

#print axioms stable_step
#print axioms stable_restore
#print axioms stable_mount_restore
#print axioms stable_append
#print axioms live_lookup
#print axioms post_append_id_failure_skips_increment
end AeneasTodoRestoreObservations
