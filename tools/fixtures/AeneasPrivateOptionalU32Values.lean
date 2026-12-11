import OptionEvidence

set_option Aeneas.customDoElab false

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem none_from_source :
    evalCalls calls [] [] program0 = .ok (.optionalU32 none) := by
  simp [source_eq0, OptionalEditingSource.absent, bind_tc_eq, pure_tc_eq]

theorem present_zero_from_source :
    evalCalls calls [] [] program1 = .ok (.optionalU32 (some 0#u32)) := by
  simp [source_eq1, OptionalEditingSource.zero, bind_tc_eq, pure_tc_eq]

theorem maximum_from_source :
    evalCalls calls [] [] program2 = .ok (.optionalU32 (some 4294967295#u32)) := by
  simp [source_eq2, OptionalEditingSource.maximum, bind_tc_eq, pure_tc_eq]

theorem call_preserves_option :
    evalCalls calls [.uint 4294967295#u32] [] program5 =
      .ok (.optionalU32 (some 4294967295#u32)) := by
  simp [source_eq5, OptionalEditingSource.from_callee, OptionalEditingSource.wrap, bind_tc_eq, pure_tc_eq]

theorem wrong_option_argument_refused :
    calls "OptionalEditingSource.preserve" [.uint 0#u32] = .fail .undef := rfl

theorem wrong_option_field_refused :
    calls "OptionalEditingSource.set_editing" [.record 0 [.uint 0#u32, .boolean true],
      .uint 4294967295#u32] = .fail .undef := rfl

theorem wrong_payload_width_refused :
    evalCalls calls [] [] (.ret (.optionalU32Some (.byteLiteral ⟨0, by decide⟩))) = .fail .undef := by
  simp [evalCalls, evalExpr]

#print axioms none_from_source
#print axioms present_zero_from_source
#print axioms maximum_from_source
#print axioms call_preserves_option
#print axioms wrong_option_argument_refused
#print axioms wrong_option_field_refused
#print axioms wrong_payload_width_refused
