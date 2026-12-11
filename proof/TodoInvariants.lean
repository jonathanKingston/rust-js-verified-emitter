import Todo.Funs

/-!
# TodoMVC model invariants

Proved over the Aeneas translation of `src/todo.rs` (`TodoModel`). A model is
`Valid` when its task IDs are positive, strictly increasing and below
`next_id`. A new model is valid, every action reachable through `dispatch`
(add, toggle, remove, set filter) and the bulk actions `edit`, `set_all` and
`clear_completed` preserve validity, and `restore` returns a valid model for
any snapshot. Task IDs therefore stay unique and are never reused.

The string functions `trim`, `is_empty`, `as_str` and `String::from` stay
opaque in `TodoFunsExternal.lean`, so these results hold for any
implementation of them. They are partial-correctness results: each holds for
every call that returns normally.
-/

open Aeneas Aeneas.Std TodoModel
set_option Aeneas.customDoElab false

namespace TodoInvariants

theorem bind_eq_ok {α β} {x : Result α} {f : α → Result β} {r : β}
    (h : Std.bind x f = Result.ok r) : ∃ a, x = Result.ok a ∧ f a = Result.ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem bind_tc_eq_ok {α β} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = Result.ok r) : ∃ a, x = Result.ok a ∧ f a = Result.ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- Partial-correctness rule for Aeneas loops: every body step from an
invariant state either continues in a smaller invariant state or finishes with
`Q`. Then any normal result of the loop satisfies `Q`. -/
theorem loop_ok {α β} (body : α → Result (ControlFlow α β)) (μ : α → Nat)
    (Inv : α → Prop) (Q : β → Prop)
    (step : ∀ x, Inv x → ∀ c, body x = .ok c →
      match c with
      | .cont y => Inv y ∧ μ y < μ x
      | .done r => Q r) :
    ∀ x, Inv x → ∀ r, loop body x = .ok r → Q r := by
  intro x
  induction hm : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro inv r hr
    rw [loop.eq_def] at hr
    obtain ⟨c, hc, rest⟩ := bind_eq_ok hr
    have s := step x inv c hc
    cases c with
    | cont y =>
      exact ih (μ y) (hm ▸ s.2) y rfl s.1 r rest
    | done r' =>
      simp at rest
      exact rest ▸ s

def ids (ts : List Task) : List Nat := ts.map (fun t => t.id.val)

/-- Task IDs are positive, strictly increasing and below `next_id`. -/
def Valid (m : Model) : Prop :=
  0 < m.next_id.val ∧ (ids m.tasks.val).Pairwise (· < ·) ∧
    ∀ i ∈ ids m.tasks.val, 0 < i ∧ i < m.next_id.val

theorem new_model_valid : ∃ m, new_model = .ok m ∧ Valid m := by
  refine ⟨_, rfl, ?_⟩
  simp [Valid, ids, alloc.vec.Vec.new]

theorem add_ok' (x y : U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z : U32, (x + y : Result U32) = Result.ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  revert e
  cases hr : (x + y : Result U32) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem add_val {x y z : U32} (h : (x + y : Result U32) = Result.ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp at e
  exact e.2.1

theorem push_val {v : alloc.vec.Vec Task} {t : Task} {v' : alloc.vec.Vec Task}
    (h : alloc.vec.Vec.push v t = .ok v') : v'.val = v.val ++ [t] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

theorem add_valid (m : Model) (input : Str) (b : Bool) (m' : Model)
    (valid : Valid m) (h : add m input = .ok (b, m')) : Valid m' := by
  unfold add at h
  obtain ⟨title, _, h⟩ := bind_tc_eq_ok h
  obtain ⟨empty, _, h⟩ := bind_tc_eq_ok h
  split at h
  · simp at h; exact h.2 ▸ valid
  split at h
  · simp at h; exact h.2 ▸ valid
  rename_i notMax
  obtain ⟨s, _, h⟩ := bind_tc_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_tc_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_tc_eq_ok h
  simp at h
  obtain ⟨_, rfl⟩ := h
  have hv := push_val hv
  obtain ⟨z, hz, hzv⟩ := add_ok' m.next_id 1#u32 (by scalar_tac)
  rw [hz] at hi
  simp at hi
  subst hi
  have hzv : z.val = m.next_id.val + 1 := by simpa using hzv
  obtain ⟨pos, sorted, bounds⟩ := valid
  unfold Valid
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · simp only [hv, ids, List.map_append, List.map_cons, List.map_nil]
    rw [List.pairwise_append]
    refine ⟨sorted, by simp, ?_⟩
    intro a ha c hc
    simp at hc
    subst hc
    exact (bounds a ha).2
  · simp only [hv, ids, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton]
    intro a ha
    rcases ha with ha | ha
    · have := bounds a ha; omega
    · subst ha; omega

theorem valid_of_sublist {m m' : Model} (valid : Valid m)
    (sub : (ids m'.tasks.val).Sublist (ids m.tasks.val)) (next : m'.next_id = m.next_id) :
    Valid m' := by
  obtain ⟨pos, sorted, bounds⟩ := valid
  refine ⟨next ▸ pos, sorted.sublist sub, ?_⟩
  intro a ha
  rw [next]
  exact bounds a (sub.subset ha)

theorem index_ok {v : alloc.vec.Vec Task} {i : Usize} {t : Task}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Task) v i = .ok t) :
    ∃ inb : i.val < v.val.length, t = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i x hx
    simp at h
    subst h
    have inb : i.val < v.val.length := by
      by_contra c
      have e : (v.val)[i.val]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      simp only [alloc.vec.Vec.getElem?_Nat_eq] at hx
      rw [e] at hx
      cases hx
    exact ⟨inb, by simp [List.getElem?_eq_getElem inb] at hx; exact hx.symm⟩

theorem index_mut_ok {v : alloc.vec.Vec Task} {i : Usize} {t : Task} {back : Task → alloc.vec.Vec Task}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Task) v i = .ok (t, back)) :
    ∃ inb : i.val < v.val.length, t = v.val[i.val] ∧ ∀ x, (back x).val = v.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := bind_tc_eq_ok h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  obtain ⟨inb, ht⟩ := index_ok (v := v) (i := i) (t := x)
    (by rw [alloc.vec.Vec.index_slice_index]; exact hx)
  exact ⟨inb, ht, fun y => by simp⟩

theorem ids_set_same (l : List Task) (i : Nat) (x : Task) (inb : i < l.length)
    (same : x.id = l[i].id) : ids (l.set i x) = ids l := by
  apply List.ext_getElem
  · simp [ids]
  · intro n h1 h2
    simp only [ids, List.getElem_map, List.getElem_set]
    split
    · subst_vars; rw [same]
    · rfl

theorem cast_lt {i : U32} {n : Usize} (h : UScalar.cast .Usize i < n) : i.val < n.val := by
  scalar_tac

theorem change_valid (m : Model) (id : U32) (rm : Bool) (b : Bool) (m' : Model)
    (valid : Valid m) (h : change m id rm = .ok (b, m')) : Valid m' := by
  unfold change at h
  obtain ⟨r, hr, h⟩ := bind_tc_eq_ok h
  obtain ⟨b1, v, n, f⟩ := r
  simp only [uncurry, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have q := loop_ok (change_loop.body m id rm) (fun i => m.tasks.val.length - i.val)
    (fun _ => True)
    (fun (r : Bool × alloc.vec.Vec Task × U32 × Filter) =>
      (ids r.2.1.val).Sublist (ids m.tasks.val) ∧ r.2.2.1 = m.next_id)
    (by
      intro i _ c hc
      unfold change_loop.body at hc
      simp only [lift, bind_ok] at hc
      split at hc
      · rename_i lt
        have lt := cast_lt lt
        obtain ⟨t, ht, hc⟩ := bind_eq_ok hc
        obtain ⟨_, rfl⟩ := index_ok ht
        split at hc
        · split at hc
          · rename_i inb _ _
            simp only [alloc.vec.Vec.remove, inb, _root_.dite_true, bind_ok, uncurry,
              Result.ok.injEq] at hc
            subst hc
            refine ⟨?_, rfl⟩
            simp only [alloc.vec.Vec.from_val, ids]
            exact (List.eraseIdx_sublist _ _).map _
          · obtain ⟨t1, ht1, hc⟩ := bind_eq_ok hc
            obtain ⟨_, rfl⟩ := index_ok ht1
            obtain ⟨tb, htb, hc⟩ := bind_eq_ok hc
            obtain ⟨t2, back⟩ := tb
            obtain ⟨inb, rfl, hback⟩ := index_mut_ok htb
            simp only [uncurry, Result.ok.injEq] at hc
            subst hc
            refine ⟨?_, rfl⟩
            dsimp only
            rw [hback, ids_set_same _ _ _ inb (by rfl)]
        · obtain ⟨i4, hi4, hc⟩ := bind_tc_eq_ok hc
          simp only [Result.ok.injEq] at hc
          subst hc
          have := add_val hi4
          refine ⟨trivial, ?_⟩
          have : (alloc.vec.Vec.len m.tasks).val = m.tasks.val.length := by simp
          scalar_tac
      · simp only [Result.ok.injEq] at hc
        subst hc
        exact ⟨List.Sublist.refl _, rfl⟩)
    0#u32 trivial (b1, v, n, f) hr
  exact valid_of_sublist valid q.1 q.2

theorem toggle_valid (m : Model) (id : U32) (b : Bool) (m' : Model)
    (valid : Valid m) (h : toggle m id = .ok (b, m')) : Valid m' :=
  change_valid m id false b m' valid h

theorem remove_valid (m : Model) (id : U32) (b : Bool) (m' : Model)
    (valid : Valid m) (h : remove m id = .ok (b, m')) : Valid m' :=
  change_valid m id true b m' valid h

theorem len_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.len v).val = v.val.length := by simp

/-- What every task-editing loop keeps: a sublist of the original IDs and the
same `next_id`. -/
def Keeps (m mm : Model) : Prop :=
  (ids mm.tasks.val).Sublist (ids m.tasks.val) ∧ mm.next_id = m.next_id

theorem set_all_valid (m : Model) (completed b : Bool) (m' : Model)
    (valid : Valid m) (h : set_all m completed = .ok (b, m')) : Valid m' := by
  unfold set_all at h
  obtain ⟨r, hr, h⟩ := bind_tc_eq_ok h
  obtain ⟨v, n, f, ch⟩ := r
  simp only [uncurry, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have q := loop_ok (fun (s : Model × Bool × U32) => set_all_loop.body completed s.1 s.2.1 s.2.2)
    (fun s => s.1.tasks.val.length - s.2.2.val)
    (fun s => Keeps m s.1)
    (fun (r : alloc.vec.Vec Task × U32 × Filter × Bool) =>
      (ids r.1.val).Sublist (ids m.tasks.val) ∧ r.2.1 = m.next_id)
    (by
      rintro ⟨mm, ch, i⟩ ⟨sub, next⟩ c hc
      dsimp only at hc
      unfold set_all_loop.body at hc
      simp only [lift, bind_ok] at hc
      split at hc
      · rename_i lt
        have lt := cast_lt lt
        obtain ⟨tb, htb, hc⟩ := bind_eq_ok hc
        obtain ⟨t, back⟩ := tb
        obtain ⟨inb, rfl, hback⟩ := index_mut_ok htb
        simp only [uncurry] at hc
        obtain ⟨cb, hcb, hc⟩ := bind_eq_ok hc
        obtain ⟨ch1, d⟩ := cb
        obtain ⟨i4, hi4, hc⟩ := bind_eq_ok hc
        simp only [Result.ok.injEq] at hc
        subst hc
        have := add_val hi4
        have same := ids_set_same mm.tasks.val _
          { mm.tasks.val[(UScalar.cast UScalarTy.Usize i).val] with done := d } inb rfl
        refine ⟨⟨?_, next⟩, ?_⟩
        · dsimp only; rw [hback, same]; exact sub
        · dsimp only
          rw [hback, List.length_set]
          rw [len_val] at lt
          scalar_tac
      · simp only [Result.ok.injEq] at hc
        subst hc
        exact ⟨sub, next⟩)
    (m, false, 0#u32) ⟨List.Sublist.refl _, rfl⟩ (v, n, f, ch) hr
  exact valid_of_sublist valid q.1 q.2

theorem edit_valid (m : Model) (id : U32) (input : Str) (b : Bool) (m' : Model)
    (valid : Valid m) (h : edit m id input = .ok (b, m')) : Valid m' := by
  unfold edit at h
  obtain ⟨title, _, h⟩ := bind_tc_eq_ok h
  obtain ⟨empty, _, h⟩ := bind_tc_eq_ok h
  split at h
  · exact remove_valid m id b m' valid h
  obtain ⟨r, hr, h⟩ := bind_tc_eq_ok h
  obtain ⟨b1, v, n, f⟩ := r
  simp only [uncurry, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have q := loop_ok (fun (s : Model × U32) => edit_loop.body id title s.1 s.2)
    (fun s => s.1.tasks.val.length - s.2.val)
    (fun s => Keeps m s.1)
    (fun (r : Bool × alloc.vec.Vec Task × U32 × Filter) =>
      (ids r.2.1.val).Sublist (ids m.tasks.val) ∧ r.2.2.1 = m.next_id)
    (by
      rintro ⟨mm, i⟩ ⟨sub, next⟩ c hc
      dsimp only at hc
      unfold edit_loop.body at hc
      simp only [lift, bind_ok] at hc
      split at hc
      · rename_i lt
        have lt := cast_lt lt
        obtain ⟨tb, htb, hc⟩ := bind_eq_ok hc
        obtain ⟨t, back⟩ := tb
        obtain ⟨inb, rfl, hback⟩ := index_mut_ok htb
        simp only [uncurry] at hc
        split at hc
        · obtain ⟨s, _, hc⟩ := bind_tc_eq_ok hc
          simp only [Result.ok.injEq] at hc
          subst hc
          refine ⟨?_, next⟩
          dsimp only
          rw [hback, ids_set_same _ _ _ inb (by rfl)]; exact sub
        · obtain ⟨i4, hi4, hc⟩ := bind_tc_eq_ok hc
          simp only [Result.ok.injEq] at hc
          subst hc
          have := add_val hi4
          refine ⟨⟨?_, next⟩, ?_⟩
          · dsimp only; rw [hback, ids_set_same _ _ _ inb (by rfl)]; exact sub
          · dsimp only
            rw [hback, List.length_set]
            rw [len_val] at lt
            scalar_tac
      · simp only [Result.ok.injEq] at hc
        subst hc
        exact ⟨sub, next⟩)
    (m, 0#u32) ⟨List.Sublist.refl _, rfl⟩ (b1, v, n, f) hr
  exact valid_of_sublist valid q.1 q.2

theorem clear_completed_valid (m : Model) (b : Bool) (m' : Model)
    (valid : Valid m) (h : clear_completed m = .ok (b, m')) : Valid m' := by
  unfold clear_completed at h
  obtain ⟨r, hr, h⟩ := bind_tc_eq_ok h
  obtain ⟨v, n, f, ch⟩ := r
  simp only [uncurry, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  have q := loop_ok (fun (s : Model × Bool × U32) => clear_completed_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.1.tasks.val.length - s.2.2.val)
    (fun s => Keeps m s.1)
    (fun (r : alloc.vec.Vec Task × U32 × Filter × Bool) =>
      (ids r.1.val).Sublist (ids m.tasks.val) ∧ r.2.1 = m.next_id)
    (by
      rintro ⟨mm, ch, i⟩ ⟨sub, next⟩ c hc
      dsimp only at hc
      unfold clear_completed_loop.body at hc
      simp only [lift, bind_ok] at hc
      split at hc
      · rename_i lt
        have lt := cast_lt lt
        rw [len_val] at lt
        obtain ⟨t, ht, hc⟩ := bind_eq_ok hc
        obtain ⟨_, rfl⟩ := index_ok ht
        split at hc
        · rename_i inb _
          have inb' : (UScalar.cast UScalarTy.Usize i).val < mm.tasks.val.length := by
            scalar_tac
          simp only [alloc.vec.Vec.remove, inb', _root_.dite_true, bind_ok, uncurry,
            Result.ok.injEq] at hc
          subst hc
          refine ⟨⟨?_, next⟩, ?_⟩
          · simp only [alloc.vec.Vec.from_val, ids]
            exact ((List.eraseIdx_sublist _ _).map _).trans sub
          · simp only [alloc.vec.Vec.from_val, List.length_eraseIdx_of_lt inb']
            scalar_tac
        · obtain ⟨i4, hi4, hc⟩ := bind_tc_eq_ok hc
          simp only [Result.ok.injEq] at hc
          subst hc
          have := add_val hi4
          refine ⟨⟨sub, next⟩, ?_⟩
          dsimp only
          scalar_tac
      · simp only [Result.ok.injEq] at hc
        subst hc
        exact ⟨sub, next⟩)
    (m, false, 0#u32) ⟨List.Sublist.refl _, rfl⟩ (v, n, f, ch) hr
  exact valid_of_sublist valid q.1 q.2

theorem set_filter_valid (m : Model) (f : Filter) (m' : Model)
    (valid : Valid m) (h : set_filter m f = .ok m') : Valid m' := by
  unfold set_filter at h
  simp only [Result.ok.injEq] at h
  subst h
  exact valid

/-- Every action the app dispatches keeps the model valid. -/
theorem dispatch_valid (m : Model) (code id : U32) (input : Str) (b : Bool) (m' : Model)
    (valid : Valid m) (h : dispatch m code id input = .ok (b, m')) : Valid m' := by
  unfold dispatch at h
  obtain ⟨r, _, h⟩ := bind_tc_eq_ok h
  split at h
  · split at h
    · exact add_valid m input b m' valid h
    · exact toggle_valid m id b m' valid h
    · exact remove_valid m id b m' valid h
    · obtain ⟨r1, _, h⟩ := bind_tc_eq_ok h
      split at h
      · obtain ⟨m1, h1, h⟩ := bind_tc_eq_ok h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ set_filter_valid m _ m1 valid h1
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact h.2 ▸ valid
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ valid

/-- Invariant of the restore loop: the tasks pushed so far have strictly
increasing positive IDs, none above the last accepted ID and all below the
saved `next_id`. -/
def Restoring (bound : U32) (s : Model × U32 × U32) : Prop :=
  (ids s.1.tasks.val).Pairwise (· < ·) ∧
    ∀ x ∈ ids s.1.tasks.val, 0 < x ∧ x ≤ s.2.2.val ∧ x < bound.val

/-- Restoring a saved snapshot always yields a valid model, whatever the
snapshot holds. -/
theorem restore_valid (saved : Snapshot) (m' : Model)
    (h : restore saved = .ok m') : Valid m' := by
  obtain ⟨m0, h0, v0⟩ := new_model_valid
  unfold restore at h
  obtain ⟨ver, _, h⟩ := bind_tc_eq_ok h
  split at h
  · rw [h0] at h; simp only [Result.ok.injEq] at h; exact h ▸ v0
  split at h
  · rw [h0] at h; simp only [Result.ok.injEq] at h; exact h ▸ v0
  rename_i nonzero
  obtain ⟨model, hm, h⟩ := bind_tc_eq_ok h
  rw [h0] at hm
  simp only [Result.ok.injEq] at hm
  subst hm
  have empty : m0.tasks.val = [] := by
    unfold new_model at h0; simp only [Result.ok.injEq] at h0; subst h0; rfl
  unfold restore_loop at h
  exact loop_ok
    (fun (s : Model × U32 × U32) => restore_loop.body m0 saved.next_id saved.tasks s.1 s.2.1 s.2.2)
    (fun s => saved.tasks.val.length - s.2.1.val)
    (Restoring saved.next_id) Valid
    (by
      rintro ⟨mm, i, prev⟩ ⟨sorted, bounds⟩ c hc
      dsimp only at hc sorted bounds
      unfold restore_loop.body at hc
      simp only [lift, bind_ok] at hc
      split at hc
      · rename_i lt
        have lt := cast_lt lt
        obtain ⟨task, _, hc⟩ := bind_eq_ok hc
        obtain ⟨s, _, hc⟩ := bind_tc_eq_ok hc
        obtain ⟨title, _, hc⟩ := bind_tc_eq_ok hc
        split at hc
        · rename_i after
          split at hc
          · rename_i below
            obtain ⟨e, _, hc⟩ := bind_tc_eq_ok hc
            split at hc
            · simp only [Result.ok.injEq] at hc; subst hc; exact v0
            obtain ⟨s1, _, hc⟩ := bind_tc_eq_ok hc
            obtain ⟨v1, hv1, hc⟩ := bind_tc_eq_ok hc
            obtain ⟨i5, hi5, hc⟩ := bind_tc_eq_ok hc
            simp only [Result.ok.injEq] at hc
            subst hc
            have hv1 := push_val hv1
            have := add_val hi5
            have after : prev.val < task.id.val := by scalar_tac
            have below : task.id.val < saved.next_id.val := by scalar_tac
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [hv1, ids, List.map_append, List.map_cons, List.map_nil]
              rw [List.pairwise_append]
              refine ⟨sorted, by simp, ?_⟩
              intro a ha c hc
              simp at hc
              subst hc
              have := bounds a ha
              omega
            · simp only [hv1, ids, List.map_append, List.map_cons, List.map_nil,
                List.mem_append, List.mem_singleton]
              intro a ha
              rcases ha with ha | ha
              · have := bounds a ha; omega
              · subst ha; omega
            · dsimp only
              rw [len_val] at lt
              scalar_tac
          · simp only [Result.ok.injEq] at hc; subst hc; exact v0
        · simp only [Result.ok.injEq] at hc; subst hc; exact v0
      · simp only [Result.ok.injEq] at hc
        subst hc
        refine ⟨?_, sorted, ?_⟩
        · dsimp only; scalar_tac
        · intro a ha
          have := bounds a ha
          exact ⟨this.1, this.2.2⟩)
    (m0, 0#u32, 0#u32) ⟨by simp [empty, ids], by simp [empty, ids]⟩ m' h

end TodoInvariants

#print axioms TodoInvariants.dispatch_valid
#print axioms TodoInvariants.restore_valid
