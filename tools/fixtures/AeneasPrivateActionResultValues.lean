import ActionEvidence
import AeneasScalarTactics

set_option Aeneas.customDoElab false

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem seven_is_open :
    evalCalls calls [.uint 7#u32] [] program0 = .ok (.enumResult 0 (some 7#u32)) := by
  simp [program0, evalCalls, evalCondition, evalExpr, equalValues, Bool.beq_eq_decide_eq, UScalar.eq_equiv_bv_eq,
    U32.ofNatCore, UScalar.ofNatCore_bv]

theorem wide_tag_is_close :
    evalCalls calls [.uint 2147483649#u32] [] program0 =
      .ok (.enumResult 0 (some 2147483649#u32)) := by
  simp [program0, evalCalls, evalCondition, evalExpr, equalValues, Bool.beq_eq_decide_eq, UScalar.eq_equiv_bv_eq,
    U32.ofNatCore, UScalar.ofNatCore_bv]

theorem max_tag_is_reset :
    evalCalls calls [.uint 4294967295#u32] [] program0 =
      .ok (.enumResult 0 (some 4294967295#u32)) := by
  simp [program0, evalCalls, evalCondition, evalExpr, equalValues, Bool.beq_eq_decide_eq, UScalar.eq_equiv_bv_eq,
    U32.ofNatCore, UScalar.ofNatCore_bv]

theorem invalid_code_returns_err :
    evalCalls calls [.uint 2147483648#u32] [] program0 = .ok (.enumResult 0 none) := by
  simp [program0, evalCalls, evalCondition, evalExpr, equalValues, Bool.beq_eq_decide_eq, UScalar.eq_equiv_bv_eq,
    U32.ofNatCore, UScalar.ofNatCore_bv]

theorem outer_failure_propagates :
    evalCalls (fun _ _ => .fail .panic) [.uint 7#u32] [] program1 = .fail .panic := by
  simp [program1, evalCalls, evalArguments, evalExpr]

theorem unknown_wrapped_tag_refused :
    calls "ActionResultSource.wrap" [.enumeration 0 8#u32] = .fail .undef := rfl

theorem wrong_wrapped_enum_refused :
    calls "ActionResultSource.wrap" [.enumeration 1 7#u32] = .fail .undef := rfl

theorem wrong_success_witness_refused :
    evalExpr [] [] (.enumResultOk 0 (.boolean true)) = none := by
  simp [evalExpr]

theorem wrong_success_layout_refused :
    evalExpr [] [] (.enumResultOk 0 (.enumLiteral 1 ⟨7, by decide⟩)) = none := by
  simp [evalExpr]

theorem source_match_takes_ok_branch :
    ActionResultSource.accepts 7#u32 = .ok true := by
  have converted : ActionResultSource.convert 7#u32 = .ok (.Ok ActionResultSource.Mode.Open) := by
    scalar_expand_matchers ActionResultSource.convert
    rfl
  simp only [ActionResultSource.accepts.eq_def, converted, Aeneas.Std.bind_ok]

theorem source_match_takes_err_branch :
    ActionResultSource.accepts 2147483648#u32 = .ok false := by
  have converted : ActionResultSource.convert 2147483648#u32 = .ok (.Err ()) := by
    scalar_expand_matchers ActionResultSource.convert
    rfl
  simp only [ActionResultSource.accepts.eq_def, converted, Aeneas.Std.bind_ok]

-- Each control evaluates the same exported match with an explicit returned
-- witness. A real checked-add failure is supplied by the extracted callee.
theorem matched_payload_keeps_wide_tag :
    evalCalls (fun _ _ => .ok (.enumResult 0 (some 2147483649#u32)))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 7#u32] [] program4 =
      .ok (.enumeration 0 2147483649#u32) := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem matched_payload_keeps_max_tag :
    evalCalls (fun _ _ => .ok (.enumResult 0 (some 4294967295#u32)))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 7#u32] [] program4 =
      .ok (.enumeration 0 4294967295#u32) := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem known_err_uses_fallback :
    evalCalls (fun _ _ => .ok (.enumResult 0 none))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 2147483649#u32] [] program4 =
      .ok (.enumeration 0 2147483649#u32) := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem matcher_unknown_tag_refused :
    evalCalls (fun _ _ => .ok (.enumResult 0 (some 8#u32)))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 7#u32] [] program4 = .fail .undef := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem matcher_wrong_nominal_refused :
    evalCalls (fun _ _ => .ok (.enumResult 1 none))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 7#u32] [] program4 = .fail .undef := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem matcher_wrong_value_refused :
    evalCalls (fun _ _ => .ok (.enumeration 0 7#u32))
      [.uint 0#u32, .uint 0#u32, .enumeration 0 7#u32] [] program4 = .fail .undef := by
  simp [program4, evalCalls, evalArguments, evalExpr, evalEnumResult, decodeEnumResult]

theorem checked_overflow_skips_both_arms :
    evalCalls calls [.uint 4294967295#u32, .uint 1#u32, encodeEnum0 ActionResultSource.Mode.Open] [] program4 =
      .fail .integerOverflow := by
  rw [source_eq4]
  have failed : ActionResultSource.checked_convert 4294967295#u32 1#u32 = .fail .integerOverflow := by
    rw [ActionResultSource.checked_convert.eq_def]
    change Aeneas.Std.bind (.fail .integerOverflow) _ = _
    exact Aeneas.Std.bind_fail _ _
  simp only [ActionResultSource.select.eq_def, failed, bind_tc_eq, bind_fail]

private def dispatchProbe (converted openArm resetArm : Result Value) : CallResolver :=
  fun callee _ =>
    if callee == "ActionResultSource.checked_convert" then converted
    else if callee == "ActionResultSource.open_mode" then openArm
    else resetArm

theorem opens_without_running_reset :
    evalCalls (dispatchProbe (.ok (.enumResult 0 (some 7#u32))) (.ok (.uint 11#u32)) (.fail .panic))
      [.uint 6#u32, .uint 1#u32, .uint 10#u32] [] program5 = .ok (.uint 11#u32) := by
  simp [program5, evalCalls, evalArguments, evalExpr, dispatchProbe, evalEnumResult,
    decodeEnumResult, evalEnumArmsCalls, evalEnumMatch]

theorem closes_without_running_calls :
    evalCalls (dispatchProbe (.ok (.enumResult 0 (some 2147483649#u32))) (.fail .panic) (.fail .panic))
      [.uint 2147483649#u32, .uint 0#u32, .uint 4294967295#u32] [] program5 = .ok (.uint 4294967295#u32) := by
  simp [program5, evalCalls, evalArguments, evalExpr, dispatchProbe, evalEnumResult,
    decodeEnumResult, evalEnumArmsCalls, evalEnumMatch]

theorem reset_preserves_selected_failure :
    evalCalls (dispatchProbe (.ok (.enumResult 0 (some 4294967295#u32))) (.ok (.uint 11#u32)) (.fail .integerOverflow))
      [.uint 4294967295#u32, .uint 0#u32, .uint 0#u32] [] program5 = .fail .integerOverflow := by
  simp [program5, evalCalls, evalArguments, evalExpr, dispatchProbe, evalEnumResult,
    decodeEnumResult, evalEnumArmsCalls, evalEnumMatch]

theorem bad_code_skips_enum_dispatch :
    evalCalls (dispatchProbe (.ok (.enumResult 0 none)) (.fail .panic) (.fail .panic))
      [.uint 8#u32, .uint 0#u32, .uint 4294967295#u32] [] program5 = .ok (.uint 4294967295#u32) := by
  simp [program5, evalCalls, evalArguments, evalExpr, dispatchProbe, evalEnumResult, decodeEnumResult]

theorem dispatch_precheck_failure :
    evalCalls calls [.uint 4294967295#u32, .uint 1#u32, .uint 5#u32] [] program5 = .fail .integerOverflow := by
  rw [source_eq5]
  have failed : ActionResultSource.checked_convert 4294967295#u32 1#u32 = .fail .integerOverflow := by
    rw [ActionResultSource.checked_convert.eq_def]
    change Aeneas.Std.bind (.fail .integerOverflow) _ = _
    exact Aeneas.Std.bind_fail _ _
  simp only [ActionResultSource.dispatch.eq_def, failed, bind_tc_eq, bind_fail]

theorem enum_dispatch_refuses_wrong_layout :
    evalEnumMatch 0 (some (.enumeration 1 7#u32)) [(7, fun _ => .ok (.uint 1#u32))] = .fail .undef := rfl

theorem enum_dispatch_refuses_unknown_tag :
    evalEnumMatch 0 (some (.enumeration 0 8#u32)) [(7, fun _ => .ok (.uint 1#u32))] = .fail .undef := rfl

#print axioms opens_without_running_reset
#print axioms closes_without_running_calls
#print axioms reset_preserves_selected_failure
#print axioms bad_code_skips_enum_dispatch
#print axioms dispatch_precheck_failure
#print axioms enum_dispatch_refuses_wrong_layout
#print axioms enum_dispatch_refuses_unknown_tag

#print axioms matched_payload_keeps_wide_tag
#print axioms matched_payload_keeps_max_tag
#print axioms known_err_uses_fallback
#print axioms matcher_unknown_tag_refused
#print axioms matcher_wrong_nominal_refused
#print axioms matcher_wrong_value_refused
#print axioms checked_overflow_skips_both_arms
#print axioms seven_is_open
#print axioms wide_tag_is_close
#print axioms max_tag_is_reset
#print axioms invalid_code_returns_err
#print axioms outer_failure_propagates
#print axioms unknown_wrapped_tag_refused
#print axioms wrong_wrapped_enum_refused
#print axioms wrong_success_witness_refused
#print axioms wrong_success_layout_refused
#print axioms source_match_takes_ok_branch
#print axioms source_match_takes_err_branch
