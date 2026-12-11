import TodoDomLinked
import AeneasByteSlices
import AeneasVectorAppend

set_option Aeneas.customDoElab false

namespace AeneasTodoOwnedCopyLoops

open Aeneas.Std TodoMvcModel

/-- The copying loops start with empty output and append at most one row
per successful increment. The premise describes a stable owned vector. -/
theorem owned_append_has_room {A B : Type} (width : System.Platform.numBits = 64)
    (source : alloc.vec.Vec A)
    (rows : alloc.vec.Vec B) (cursor : U32)
    (dense : source.val.length ≤ U32.max)
    (accumulated : rows.val.length ≤ cursor.val)
    (entered : UScalar.cast .Usize cursor < source.len) : rows.val.length < U32.max := by
  change (UScalar.cast .Usize cursor).val < source.len.val at entered
  rw [AeneasByteSlices.u32_to_usize_preserves_nat64 width] at entered
  change cursor.val < source.val.length at entered
  exact accumulated.trans_lt (entered.trans_le dense)

theorem empty_initial_rows {T : Type} :
    (alloc.vec.Vec.new T).val.length ≤ (0#u32 : U32).val := by
  simp [alloc.vec.Vec.new]

theorem owned_snapshot_step_classified (width : System.Platform.numBits = 64)
    (model : todo.Model) (dense : model.tasks.val.length ≤ U32.max)
    (rows : alloc.vec.Vec todo.SavedTask) (cursor : U32)
    (rank : rows.val.length ≤ cursor.val) :
    let step := todo.snapshot_loop.body model rows cursor
    (∃ error, step = .fail error) ∨ (∃ result, step = .ok (.done result)) ∨
      (∃ next, step = .ok (.cont next) ∧ next.1.val.length ≤ next.2.val) := by
  dsimp only
  rw [todo.snapshot_loop.body.eq_def]
  simp only [lift, bind_ok]
  split
  · rename_i entered
    have fits := owned_append_has_room width model.tasks rows cursor dense rank entered
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    split
    · rw [bind_fail]
      exact .inl ⟨_, rfl⟩
    · rename_i _ task _
      rw [bind_ok, TodoMvcModel.alloc.string.String.as_str, AeneasBorrowedText.borrowOwned]
      split
      · erw [bind_ok, TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
          AeneasBorrowedText.toOwned]
        split
        · erw [bind_ok]
          rw [AeneasVectorAppend.push_bounded _ _ fits, bind_ok]
          simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk]
          cases added : UScalar.tryMkOpt .U32 (cursor.val + (1#u32).val) with
          | none =>
            simp only [Result.ofOption, bind_fail]
            exact .inl ⟨_, rfl⟩
          | some next =>
            simp only [Result.ofOption, bind_ok]
            refine .inr (.inr ⟨_, rfl, ?_⟩)
            simp only [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]
            unfold UScalar.tryMkOpt at added
            split at added
            · rename_i h
              have same := Option.some.inj added
              subst next
              scalar_tac
            · contradiction
        · rw [bind_fail]
          exact .inl ⟨_, rfl⟩
      · rw [bind_fail]
        exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)

abbrev ViewState := todo.Model × alloc.vec.Vec todo.Task × U32 × U32
abbrev ViewResult := todo.Filter × alloc.vec.Vec todo.Task × U32 × U32

def visibleRow (filter : todo.Filter) (task : todo.Task) : Bool :=
  match filter with
  | .All => true
  | .Active => !task.done
  | .Completed => task.done

noncomputable def owned_view_step (model : todo.Model) (rows : alloc.vec.Vec todo.Task)
    (cursor active : U32) : Result (ControlFlow ViewState ViewResult) :=
  let index := UScalar.cast .Usize cursor
  if index < model.tasks.len then
    Aeneas.Std.bind
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice todo.Task) model.tasks index)
      fun row => Aeneas.Std.bind (if row.done then .ok active else active + 1#u32) fun count =>
        Aeneas.Std.bind (if visibleRow model.filter row then
          Aeneas.Std.bind (todo.task_copy row) rows.push else .ok rows) fun rows =>
        Aeneas.Std.bind (cursor + 1#u32) fun next => .ok (.cont (model, rows, next, count))
  else .ok (.done (model.filter, rows, cursor, active))

theorem owned_view_step_from_source (model : todo.Model) (rows : alloc.vec.Vec todo.Task)
    (cursor active : U32) : todo.view_loop.body model rows cursor active =
      owned_view_step model rows cursor active := by
  obtain ⟨tasks, nextId, filter⟩ := model
  cases filter <;>
    simp [todo.view_loop.body.eq_def, owned_view_step, visibleRow, lift, bind_ok,
      Aeneas.Std.bind_assoc, Bool.not_eq_true]
  split
  · congr 1
    funext row
    by_cases done : row.done = true <;> simp [done, bind_ok, Aeneas.Std.bind_assoc]
  · rfl

def view_outcome (step : Result (ControlFlow ViewState ViewResult)) : Prop :=
  (∃ error, step = .fail error) ∨ (∃ result, step = .ok (.done result)) ∨
    (∃ next, step = .ok (.cont next) ∧
      next.1.tasks.val.length ≤ U32.max ∧ next.2.1.val.length ≤ next.2.2.1.val)

private theorem classified_view_increment (model : todo.Model) (rows : alloc.vec.Vec todo.Task)
    (cursor count : U32) (dense : model.tasks.val.length ≤ U32.max)
    (rank : rows.val.length ≤ cursor.val + 1) :
    view_outcome (Aeneas.Std.bind (cursor + 1#u32) fun next =>
      .ok (.cont (model, rows, next, count))) := by
  unfold view_outcome
  simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk]
  cases added : UScalar.tryMkOpt .U32 (cursor.val + (1#u32).val) with
  | none =>
    simp only [Result.ofOption, bind_fail]
    exact .inl ⟨_, rfl⟩
  | some next =>
    simp only [Result.ofOption, bind_ok]
    refine .inr (.inr ⟨_, rfl, dense, ?_⟩)
    unfold UScalar.tryMkOpt at added
    split at added
    · have same := Option.some.inj added
      subst next
      scalar_tac
    · contradiction

private theorem classified_view_row (model : todo.Model) (rows : alloc.vec.Vec todo.Task)
    (cursor count : U32) (row : todo.Task) (dense : model.tasks.val.length ≤ U32.max)
    (rank : rows.val.length ≤ cursor.val) (room : rows.val.length < U32.max) :
    view_outcome (Aeneas.Std.bind (if visibleRow model.filter row then
      Aeneas.Std.bind (todo.task_copy row) rows.push else .ok rows) fun rows =>
      Aeneas.Std.bind (cursor + 1#u32) fun next => .ok (.cont (model, rows, next, count))) := by
  split
  · rw [todo.task_copy.eq_def, TodoMvcModel.alloc.string.String.as_str,
      AeneasBorrowedText.borrowOwned]
    split
    · erw [bind_ok, TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
        AeneasBorrowedText.toOwned]
      split
      · erw [bind_ok, bind_ok]
        rw [AeneasVectorAppend.push_bounded _ _ room, bind_ok]
        apply classified_view_increment model _ cursor count dense
        simp only [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]
        omega
      · simp only [bind_fail]
        exact .inl ⟨_, rfl⟩
    · simp only [bind_fail]
      exact .inl ⟨_, rfl⟩
  · rw [bind_ok]
    exact classified_view_increment model rows cursor count dense (by omega)

theorem owned_view_step_classified (width : System.Platform.numBits = 64)
    (model : todo.Model) (rows : alloc.vec.Vec todo.Task) (cursor active : U32)
    (dense : model.tasks.val.length ≤ U32.max) (rank : rows.val.length ≤ cursor.val) :
    view_outcome (todo.view_loop.body model rows cursor active) := by
  rw [owned_view_step_from_source]
  unfold owned_view_step
  dsimp only
  split
  · rename_i entered
    have room := owned_append_has_room width model.tasks rows cursor dense rank entered
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    split
    · rw [bind_fail]
      exact .inl ⟨_, rfl⟩
    · rename_i _ row _
      rw [bind_ok]
      split
      · rw [bind_ok]
        exact classified_view_row model rows cursor active row dense rank room
      · simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk]
        cases UScalar.tryMkOpt .U32 (active.val + (1#u32).val) with
        | none =>
          simp only [Result.ofOption, bind_fail]
          exact .inl ⟨_, rfl⟩
        | some count =>
          simp only [Result.ofOption, bind_ok]
          exact classified_view_row model rows cursor count row dense rank room
  · exact .inr (.inl ⟨_, rfl⟩)

#print axioms owned_append_has_room
#print axioms empty_initial_rows
#print axioms owned_snapshot_step_classified
#print axioms owned_view_step_from_source
#print axioms owned_view_step_classified

end AeneasTodoOwnedCopyLoops
