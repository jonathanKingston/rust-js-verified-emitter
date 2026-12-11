import MatchEvidence

set_option Aeneas.customDoElab false
open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem zero_is_a_present_payload :
    evalCalls calls [.optionalU32 (some 0#u32), .uint 97#u32] [] program2 = .ok (.uint 0#u32) := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem maximum_is_a_present_payload :
    evalCalls calls [.optionalU32 (some 4294967295#u32), .uint 97#u32] [] program2 = .ok (.uint 4294967295#u32) := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem none_uses_the_saved_fallback :
    evalCalls calls [.optionalU32 none, .uint 97#u32] [] program2 = .ok (.uint 97#u32) := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem unwrapped_u32_is_not_an_option :
    evalCalls calls [.uint 0#u32, .uint 97#u32] [] program2 = .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem missing_subject_refuses :
    evalCalls calls [] [] program2 = .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem other_option_layout_refuses :
    evalCalls calls [.optionalRecord 0 none, .uint 97#u32] [] program2 = .fail .undef := by
  simp [program2, evalCalls, evalExpr, evalOptionalU32]

theorem absent_choice_skips_both_arithmetic_operations :
    evalCalls calls [.boolean false, .uint 4294967295#u32, .uint 4294967295#u32, .uint 97#u32] [] program1 =
      .ok (.uint 97#u32) := by
  rw [source_eq1]
  have chosen : OptionalU32MatchSource.checked_choice false 4294967295#u32 = .ok none := rfl
  simp only [OptionalU32MatchSource.checked_select.eq_def, chosen, bind_tc_eq, bind_ok, pure_tc_eq]

theorem overflow_before_the_match_propagates :
    evalCalls calls [.boolean true, .uint 4294967295#u32, .uint 0#u32, .uint 97#u32] [] program1 =
      .fail .integerOverflow := by
  rw [source_eq1]
  have failed : OptionalU32MatchSource.checked_choice true 4294967295#u32 = .fail .integerOverflow := by
    rw [OptionalU32MatchSource.checked_choice.eq_def]
    change Aeneas.Std.bind (.fail .integerOverflow) _ = _
    exact Aeneas.Std.bind_fail _ _
  simp only [OptionalU32MatchSource.checked_select.eq_def, failed, bind_tc_eq, bind_fail]

theorem failure_inside_the_some_arm_propagates :
    evalCalls calls [.boolean true, .uint 0#u32, .uint 2#u32, .uint 97#u32] [] program1 =
      .fail .integerOverflow := by
  rw [source_eq1]
  have added : (0#u32 + 1#u32) = Result.ok 1#u32 := rfl
  have chosen : OptionalU32MatchSource.checked_choice true 0#u32 = .ok (some 1#u32) := by
    simp only [OptionalU32MatchSource.checked_choice.eq_def, ite_true, added, bind_ok]
  have failed : (1#u32 - 2#u32) = (Result.fail .integerOverflow : Result U32) := rfl
  simp only [OptionalU32MatchSource.checked_select.eq_def, chosen, bind_tc_eq, bind_ok, failed, bind_fail]

#print axioms zero_is_a_present_payload
#print axioms maximum_is_a_present_payload
#print axioms none_uses_the_saved_fallback
#print axioms unwrapped_u32_is_not_an_option
#print axioms missing_subject_refuses
#print axioms other_option_layout_refuses
#print axioms absent_choice_skips_both_arithmetic_operations
#print axioms overflow_before_the_match_propagates
#print axioms failure_inside_the_some_arm_propagates
