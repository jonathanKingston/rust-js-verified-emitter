import IndexEvidence

set_option Aeneas.customDoElab false
open Aeneas.Std AeneasScalar AeneasCallsArtifact

private def words : alloc.vec.Vec U32 := alloc.vec.Vec.from [4#u32, 7#u32, 9#u32] (by scalar_tac)

private theorem word_at_one (alternate : Usize) :
    IndexSource.read_word words 1#usize alternate = .ok 7#u32 := by
  rw [IndexSource.read_word.eq_def, alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, words]

private theorem word_at_length (alternate : Usize) :
    IndexSource.read_word words 3#usize alternate = .fail .arrayOutOfBounds := by
  rw [IndexSource.read_word.eq_def, alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, words]

theorem scalar_index_preserves_original_selection :
    evalCalls calls [encodeVector .u32 Value.uint words, .usize 1#usize, .usize 0#usize] [] program2 =
      .ok (.uint 7#u32) := by
  rw [source_eq2, word_at_one]
  simp only [bind_tc_eq, bind_ok, pure_tc_eq]

private def tickets : alloc.vec.Vec IndexSource.Ticket :=
  alloc.vec.Vec.from [⟨3#u32, true⟩, ⟨5#u32, false⟩] (by scalar_tac)

theorem nominal_index_returns_the_same_fields :
    evalCalls calls [encodeVector (.record 0) encodeRecord0 tickets, .usize 1#usize] [] program3 =
      .ok (.record 0 [.uint 5#u32, .boolean false]) := by
  have read : IndexSource.read_ticket tickets 1#usize = .ok ⟨5#u32, false⟩ := by
    rw [IndexSource.read_ticket.eq_def, alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, tickets]
  rw [source_eq3, read]
  simp only [bind_tc_eq, bind_ok, pure_tc_eq, encodeRecord0]

theorem wide_index_rejects_before_conversion (index : Usize) (exactIndex : index.val = 9007199254740993) :
    evalCalls calls [encodeVector .u32 Value.uint words, .usize index, .usize 1#usize] [] program2 =
      .fail .arrayOutOfBounds := by
  have read : IndexSource.read_word words index 1#usize = .fail .arrayOutOfBounds := by
    rw [IndexSource.read_word.eq_def, alloc.vec.Vec.index_slice_index]
    simp [alloc.vec.Vec.index_usize, words, exactIndex]
  rw [source_eq2, read]
  simp only [bind_tc_eq, bind_fail]

theorem arithmetic_failure_before_index_takes_precedence :
    evalCalls calls [encodeVector .u32 Value.uint words, .uint 3#u32, .uint 4294967295#u32, .uint 0#u32] [] program0 =
      .fail .integerOverflow := by
  rw [source_eq0, IndexSource.checked_word.eq_def]
  have overflow : (4294967295#u32 + 1#u32) = Result.fail .integerOverflow := rfl
  simp only [overflow, bind_tc_eq, bind_fail]

theorem out_of_bounds_failure_skips_arithmetic_continuation :
    evalCalls calls [encodeVector .u32 Value.uint words, .uint 3#u32, .uint 0#u32, .uint 100#u32] [] program0 =
      .fail .arrayOutOfBounds := by
  rw [source_eq0, IndexSource.checked_word.eq_def]
  have added : (0#u32 + 1#u32) = Result.ok 1#u32 := rfl
  have index : UScalar.cast .Usize 3#u32 = 3#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp only [added, bind_tc_eq, bind_ok, lift, index, word_at_length, bind_fail]

theorem arithmetic_failure_after_successful_index_is_preserved :
    evalCalls calls [encodeVector .u32 Value.uint words, .uint 1#u32, .uint 0#u32, .uint 100#u32] [] program0 =
      .fail .integerOverflow := by
  rw [source_eq0, IndexSource.checked_word.eq_def]
  have added : (0#u32 + 1#u32) = Result.ok 1#u32 := rfl
  have index : UScalar.cast .Usize 1#u32 = 1#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  have underflow : (7#u32 - 100#u32) = (Result.fail .integerOverflow : Result U32) := rfl
  simp only [added, bind_tc_eq, bind_ok, lift, index, word_at_one, underflow, bind_fail]

theorem wrong_index_width_is_refused :
    evalCalls calls [encodeVector .u32 Value.uint words, .uint 1#u32, .usize 0#usize] [] program2 =
      .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalVectorIndex, encodeVector]

theorem missing_index_is_refused :
    evalCalls calls [encodeVector .u32 Value.uint words] [] program2 = .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalVectorIndex, encodeVector]

theorem wrong_vector_layout_is_refused :
    evalCalls calls [.vector .u8 [.byte 4#u8], .usize 0#usize, .usize 0#usize] [] program2 =
      .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalVectorIndex]

theorem malformed_nominal_vector_is_refused_before_lookup :
    calls "IndexSource.read_ticket" [.vector (.record 0) [.record 0 [.uint 5#u32]], .usize 0#usize] =
      .fail .undef := rfl

#print axioms scalar_index_preserves_original_selection
#print axioms nominal_index_returns_the_same_fields
#print axioms wide_index_rejects_before_conversion
#print axioms arithmetic_failure_before_index_takes_precedence
#print axioms out_of_bounds_failure_skips_arithmetic_continuation
#print axioms arithmetic_failure_after_successful_index_is_preserved
#print axioms wrong_index_width_is_refused
#print axioms missing_index_is_refused
#print axioms wrong_vector_layout_is_refused
#print axioms malformed_nominal_vector_is_refused_before_lookup
