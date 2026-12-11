import TodoDomLinked
import AeneasVectorAppend

-- The extracted owned loop reuses one SavedTask and reads its immutable id.
-- Live browser projections can observe a different value at each access.
open Aeneas.Std TodoMvcModel
set_option Aeneas.customDoElab false

theorem restore_owned_step_classified (original model : todo.Model) (nextId cursor previous : U32)
    (rows : alloc.vec.Vec todo.SavedTask)
    (rank : model.tasks.val.length ≤ previous.val) (below : previous.val < U32.max) :
    let step := todo.restore_loop.body original nextId rows model cursor previous
    (∃ e, step = .fail e) ∨ (∃ out, step = .ok (.done out)) ∨
      (∃ next, step = .ok (.cont next) ∧
        next.1.tasks.val.length ≤ next.2.2.val ∧ next.2.2.val < U32.max) := by
  have fits := rank.trans_lt below
  dsimp only
  rw [todo.restore_loop.body.eq_def]
  simp only [lift, bind_ok]
  split
  · rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    split
    · rw [bind_fail]
      exact .inl ⟨_, rfl⟩
    · rename_i _ task _
      rw [bind_ok, TodoMvcModel.alloc.string.String.as_str, AeneasBorrowedText.borrowOwned]
      split
      · erw [bind_ok, TodoMvcModel.core.str.Str.trim, AeneasBorrowedText.trim]
        simp only [Aeneas.Std.bind_assoc, AeneasBorrowedText.toOwned]
        split
        · erw [bind_ok]
          split
          · erw [bind_ok]
            split
            · rename_i increasing
              split
              · rename_i idInside
                erw [TodoMvcModel.core.str.Str.is_empty, AeneasBorrowedText.isEmpty, bind_ok]
                split
                · exact .inr (.inl ⟨_, rfl⟩)
                · erw [TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
                    AeneasBorrowedText.toOwned]
                  split
                  · erw [bind_ok]
                    rw [AeneasVectorAppend.push_bounded _ _ fits, bind_ok]
                    simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk]
                    cases UScalar.tryMkOpt .U32 (cursor.val + (1#u32).val) with
                    | none =>
                      simp only [Result.ofOption, bind_fail]
                      exact .inl ⟨_, rfl⟩
                    | some _ =>
                      simp only [Result.ofOption, bind_ok]
                      refine .inr (.inr ⟨_, rfl, ?_⟩)
                      simp only [alloc.vec.Vec.from_val, List.length_append, List.length_singleton]
                      have previousLt : previous.val < task.id.val := (UScalar.lt_equiv _ _).mp increasing
                      have currentLt : task.id.val < nextId.val := (UScalar.lt_equiv _ _).mp idInside
                      have nextIdFits : nextId.val ≤ U32.max := by scalar_tac
                      omega
                  · rw [bind_fail]
                    exact .inl ⟨_, rfl⟩
              · exact .inr (.inl ⟨_, rfl⟩)
            · exact .inr (.inl ⟨_, rfl⟩)
          · rw [bind_fail]
            exact .inl ⟨_, rfl⟩
        · rw [bind_fail]
          exact .inl ⟨_, rfl⟩
      · rw [bind_fail]
        exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)

theorem restore_owned_cont_keeps_dense_rank (original model : todo.Model) (nextId cursor previous : U32)
    (rows : alloc.vec.Vec todo.SavedTask) (next : todo.Model × U32 × U32)
    (rank : model.tasks.val.length ≤ previous.val) (below : previous.val < U32.max)
    (continued : todo.restore_loop.body original nextId rows model cursor previous = .ok (.cont next)) :
    next.1.tasks.val.length ≤ next.2.2.val ∧ next.2.2.val < U32.max := by
  rcases restore_owned_step_classified original model nextId cursor previous rows rank below with
    ⟨_, failed⟩ | ⟨_, done⟩ | ⟨after, good, ranked⟩
  · exact (fail_not_ok (failed.symm.trans continued)).elim
  · have shape := Result.ok_injective (done.symm.trans continued)
    cases shape
  · have same := ControlFlow.cont.inj (Result.ok_injective (good.symm.trans continued))
    subst next
    exact ranked

theorem restore_owned_initial_dense_rank (model : todo.Model) (initial : todo.new_model = .ok model) :
    model.tasks.val.length ≤ (0#u32).val ∧ (0#u32).val < U32.max := by
  rw [todo.new_model.eq_def] at initial
  have modelShape := Result.ok_injective initial
  subst model
  constructor
  · change 0 ≤ (0#u32).val
    exact Nat.zero_le _
  · scalar_tac

/-- Each continuing state of the extracted owned restore, from its real
initial model, can use the shared dense append. -/
theorem restore_owned_reachable_append_fits (model : todo.Model) (nextId : U32)
    (rows : alloc.vec.Vec todo.SavedTask) (current : todo.Model × U32 × U32)
    (initial : todo.new_model = .ok model)
    (reachable : Relation.ReflTransGen
      (fun before after : todo.Model × U32 × U32 =>
        todo.restore_loop.body model nextId rows before.1 before.2.1 before.2.2 = .ok (.cont after))
      (model, 0#u32, 0#u32) current) : current.1.tasks.val.length < U32.max := by
  have ranked : current.1.tasks.val.length ≤ current.2.2.val ∧ current.2.2.val < U32.max := by
    induction reachable with
    | refl => exact restore_owned_initial_dense_rank model initial
    | tail _ continued ih => exact restore_owned_cont_keeps_dense_rank _ _ _ _ _ _ _ ih.1 ih.2 continued
  exact ranked.1.trans_lt ranked.2

#print axioms restore_owned_step_classified
#print axioms restore_owned_reachable_append_fits
#print axioms restore_owned_cont_keeps_dense_rank
#print axioms restore_owned_initial_dense_rank
