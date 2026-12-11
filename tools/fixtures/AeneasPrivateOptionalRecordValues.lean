import OptionalEvidence

set_option Aeneas.customDoElab false
open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem some_zero_is_present :
    evalCalls calls [.boolean true, .uint 0#u32, .boolean false] [] program0 =
      .ok (.optionalRecord 0 (some (.record 0 [.uint 0#u32, .boolean false]))) := by
  simp [program0, evalCalls, evalExpr, evalCondition, optionalRecordPayloadMatches,
    optionalRecordFieldsMatch, optionalRecordFieldMatches]

theorem ordinary_none_is_absent :
    evalCalls calls [.boolean false, .uint 4294967295#u32, .boolean true] [] program0 =
      .ok (.optionalRecord 0 none) := by
  simp [program0, evalCalls, evalExpr, evalCondition]

theorem maximum_is_preserved :
    evalCalls calls [.boolean true, .uint 4294967295#u32, .boolean true] [] program0 =
      .ok (.optionalRecord 0 (some (.record 0 [.uint 4294967295#u32, .boolean true]))) := by
  simp [program0, evalCalls, evalExpr, evalCondition, optionalRecordPayloadMatches,
    optionalRecordFieldsMatch, optionalRecordFieldMatches]

theorem sentinel_zero_is_absent :
    evalCalls calls [.uint 0#u32] [] program1 = .ok (.optionalRecord 0 none) := by
  rw [source_eq1]
  simp only [OptionalRecordSource.sentinel, ite_true, bind_tc_eq, bind_ok,
    pure_tc_eq, optional_record_none0]

private noncomputable def runWitness (witness : Value) : Result Value :=
  evalCalls (fun _ _ => .ok witness) [.boolean true, .uint 1#u32, .boolean true, .uint 55#u32] [] program2

theorem present_selects_the_payload :
    runWitness (.optionalRecord 0 (some (.record 0 [.uint 0#u32, .boolean false]))) =
      .ok (.uint 0#u32) := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord,
    optionalRecordPayloadMatches, optionalRecordFieldsMatch, optionalRecordFieldMatches]

theorem absent_uses_saved_fallback :
    runWitness (.optionalRecord 0 none) = .ok (.uint 55#u32) := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord]

theorem wrong_option_nominal_refused :
    runWitness (.optionalRecord 1 none) = .fail .undef := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord]

theorem wrong_record_nominal_refused :
    runWitness (.optionalRecord 0 (some (.record 1 [.uint 0#u32, .boolean false]))) = .fail .undef := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord, optionalRecordPayloadMatches]

theorem wrong_field_type_refused :
    runWitness (.optionalRecord 0 (some (.record 0 [.uint 0#u32, .uint 1#u32]))) = .fail .undef := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord,
    optionalRecordPayloadMatches, optionalRecordFieldsMatch, optionalRecordFieldMatches]

theorem missing_field_refused :
    runWitness (.optionalRecord 0 (some (.record 0 [.uint 0#u32]))) = .fail .undef := by
  simp [runWitness, program2, evalCalls, evalExpr, evalArguments, evalOptionalRecord,
    optionalRecordPayloadMatches, optionalRecordFieldsMatch, optionalRecordFieldMatches]

theorem constructor_refuses_a_nonrecord :
    evalExpr [.uint 1#u32] [] (.optionalRecordSome 0 [.u32, .bool] (.param 0)) = none := by
  simp [evalExpr, optionalRecordPayloadMatches, optionalRecordFieldMatches]

#print axioms some_zero_is_present
#print axioms ordinary_none_is_absent
#print axioms maximum_is_preserved
#print axioms sentinel_zero_is_absent
#print axioms present_selects_the_payload
#print axioms absent_uses_saved_fallback
#print axioms wrong_option_nominal_refused
#print axioms wrong_record_nominal_refused
#print axioms wrong_field_type_refused
#print axioms missing_field_refused
#print axioms constructor_refuses_a_nonrecord
