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
