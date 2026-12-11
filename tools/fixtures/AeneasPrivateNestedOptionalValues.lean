import NestedEvidence

set_option Aeneas.customDoElab false
open Aeneas.Std AeneasScalar AeneasCallsArtifact

private def rows : alloc.vec.Vec NestedOptionalSource.SavedTask :=
  alloc.vec.Vec.from [⟨0#u32, false, ""⟩, ⟨4294967295#u32, true, "é\x00🦀"⟩] (by scalar_tac)

private def noRows : alloc.vec.Vec NestedOptionalSource.SavedTask :=
  alloc.vec.Vec.from [] (by scalar_tac)

theorem saved_payload_keeps_exact_fields_and_order :
    evalCalls calls [.boolean true, .uint 1#u32, .uint 4294967295#u32,
      encodeVector (.record 0) encodeRecord0 rows] [] program0 =
      .ok (.optionalRecord 1 (some (.record 1 [.record 2 [.uint 1#u32, .uint 4294967295#u32],
        .vector (.record 0) [.record 0 [.uint 0#u32, .boolean false, .string ""],
          .record 0 [.uint 4294967295#u32, .boolean true, .string "é\x00🦀"]]]))) := by
  rw [source_eq0, NestedOptionalSource.save.eq_def]
  simp [encodeOptionRecord1, encodeOptionalRecord, encodeRecord1, encodeRecord2, encodeRecord0,
    encodeVector, rows, pure_tc_eq, bind_tc_eq, bind_ok]

theorem present_selects_the_original_first_row :
    evalCalls calls [.boolean true, encodeVector (.record 0) encodeRecord0 rows, .uint 0#u32,
      .uint 99#u32] [] program1 = .ok (.uint 0#u32) := by
  rw [source_eq1, NestedOptionalSource.select.eq_def, NestedOptionalSource.save.eq_def]
  have index : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  simp [lift, pure_tc_eq, bind_tc_eq, bind_ok, index, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, rows]

theorem absent_skips_index_and_returns_fallback :
    evalCalls calls [.boolean false, encodeVector (.record 0) encodeRecord0 noRows, .uint 0#u32,
      .uint 99#u32] [] program1 = .ok (.uint 99#u32) := by
  rw [source_eq1, NestedOptionalSource.select.eq_def, NestedOptionalSource.save.eq_def]
  simp [pure_tc_eq, bind_tc_eq, bind_ok]

theorem present_empty_retains_index_failure :
    evalCalls calls [.boolean true, encodeVector (.record 0) encodeRecord0 noRows, .uint 0#u32,
      .uint 99#u32] [] program1 = .fail .arrayOutOfBounds := by
  rw [source_eq1, NestedOptionalSource.select.eq_def, NestedOptionalSource.save.eq_def]
  simp [lift, bind_tc_eq, bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, noRows]

private def header : Value := .record 2 [.uint 1#u32, .uint 7#u32]
private def witness (head tasks : Value) : Value := .optionalRecord 1 (some (.record 1 [head, tasks]))

-- Substitute the private save caller's result. This is not a host binding.
private noncomputable def runWitness (value : Value) : Result Value :=
  evalCalls (fun _ _ => .ok value)
    [.boolean true, .vector (.record 0) [], .uint 0#u32, .uint 99#u32] [] program1

macro "refuse_nested_witness" : tactic =>
  `(tactic| simp [runWitness, witness, header, program1, evalCalls, evalExpr, evalArguments, evalOptionalRecord,
    optionalRecordPayloadMatches, optionalRecordFieldsMatch, optionalRecordFieldMatches, optionalVectorElement])

theorem wrong_nested_record_refused :
    runWitness (witness (.record 0 [.uint 1#u32, .uint 7#u32]) (.vector (.record 0) [])) =
      .fail .undef := by refuse_nested_witness

theorem wrong_vector_tag_refused :
    runWitness (witness header (.vector (.record 2) [])) = .fail .undef := by refuse_nested_witness

theorem wrong_row_nominal_refused :
    runWitness (witness header (.vector (.record 0)
      [.record 2 [.uint 0#u32, .boolean false, .string ""]])) = .fail .undef := by refuse_nested_witness

theorem malformed_later_row_refuses_before_first_selection :
    runWitness (witness header (.vector (.record 0)
      [.record 0 [.uint 0#u32, .boolean false, .string ""],
       .record 0 [.uint 1#u32, .boolean true]])) = .fail .undef := by refuse_nested_witness

theorem wrong_row_field_order_refused :
    runWitness (witness header (.vector (.record 0)
      [.record 0 [.boolean false, .uint 0#u32, .string ""]])) = .fail .undef := by refuse_nested_witness

theorem forged_vector_schema_refused_even_for_an_empty_vector :
    optionalRecordFieldMatches (.vector (.record 0) (.record 2 [])) (.vector (.record 0) []) = false := rfl

#print axioms saved_payload_keeps_exact_fields_and_order
#print axioms present_selects_the_original_first_row
#print axioms absent_skips_index_and_returns_fallback
#print axioms present_empty_retains_index_failure
#print axioms wrong_nested_record_refused
#print axioms wrong_vector_tag_refused
#print axioms wrong_row_nominal_refused
#print axioms malformed_later_row_refuses_before_first_selection
#print axioms wrong_row_field_order_refused
#print axioms forged_vector_schema_refused_even_for_an_empty_vector
