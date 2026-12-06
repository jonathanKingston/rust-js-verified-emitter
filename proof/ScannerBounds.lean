import Scanner

open Aeneas Aeneas.Std MarkdownModel

private theorem scan_loop_bounded (chunk : Slice U8) (phase headings offset : U32)
    (lengthBound : chunk.length ≤ U32.max)
    (validPhase : phase.val ≤ 2) (validOffset : offset.val ≤ chunk.length)
    (room : headings.val + (chunk.length - offset.val) ≤ U32.max) :
    scan_loop chunk phase headings offset ⦃ state => state.1.val ≤ 2 ⦄ := by
  unfold scan_loop
  apply loop.spec_decr_nat (fun state => chunk.length - state.2.2.val)
    (fun state => state.1.val ≤ 2 ∧ state.2.2.val ≤ chunk.length ∧
      state.2.1.val + (chunk.length - state.2.2.val) ≤ U32.max)
    _ _ _ ?_ ⟨validPhase, validOffset, room⟩
  rintro ⟨phase, headings, offset⟩ ⟨validPhase, validOffset, room⟩
  unfold scan_loop.body
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize offset (by scalar_tac))
  intro i hi
  by_cases hlt : i < chunk.len
  · rw [ite_eq_left hlt]
    have bound : offset.val < chunk.length := by
      change i.val < (Slice.len chunk).val at hlt
      simpa [hi, Slice.len_val] using hlt
    apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize offset (by scalar_tac))
    intro i2 hi2
    apply WP.spec_bind (Slice.index_usize_spec chunk i2 (by simpa [hi2] using bound))
    intro byte _
    apply WP.spec_bind (U32.add_spec (x := offset) (y := 1#u32) (by scalar_tac))
    intro offset1 nextOffset
    by_cases atStart : phase = 0#u32 <;> by_cases afterHash : phase = 1#u32 <;>
      simp only [atStart, afterHash, ite_true, ite_false] <;> split <;>
      first
      | solve | simp [WP.spec_ok]; scalar_tac
      | apply WP.spec_bind (U32.add_spec (x := headings) (y := 1#u32) (by scalar_tac))
        intro headings1 nextHeadings
        simp [WP.spec_ok]
        scalar_tac
  · rw [ite_eq_right hlt]
    exact (WP.spec_ok _).mpr validPhase

/-- With a valid incoming phase and room for at most one heading per byte,
    a chunk scan terminates normally and keeps the phase in `0..=2`. -/
theorem scan_bounded (chunk : Slice U8) (phase headings : U32)
    (valid : phase.val ≤ 2) (room : headings.val + chunk.length ≤ U32.max) :
    scan chunk phase headings ⦃ state => state.phase.val ≤ 2 ⦄ := by
  unfold scan
  step with scan_loop_bounded
  assumption

#print axioms scan_bounded
