import AeneasScalar
import Lean

/- Compositional laws for the existing logical encoder. Certificates use these
opaque kernel-checked equalities to avoid repeatedly normalizing a complete
nested IR while checking document bytes. No executable/native decision oracle. -/
namespace AeneasScalar

theorem encodeExpr_equal_bytes (a b : ScalarExpr) :
    encodeExpr (.equal a b) = "[\"equal\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_different_bytes (a b : ScalarExpr) :
    encodeExpr (.different a b) = "[\"different\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_less_bytes (a b : ScalarExpr) :
    encodeExpr (.less a b) = "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_greater_bytes (a b : ScalarExpr) :
    encodeExpr (.greater a b) = "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeExpr_not_bytes (a : ScalarExpr) :
    encodeExpr (.not a) = "[\"not\"," ++ encodeExpr a ++ "]" := rfl
theorem encodeExpr_field_bytes (id index : Nat) (base : ScalarExpr) :
    encodeExpr (.field id index base) = "[\"field\"," ++ toString id ++ "," ++ toString index ++ "," ++ encodeExpr base ++ "]" := rfl

theorem encodeExpr_record_bytes (id : Nat) (fields : List ScalarExpr) :
    encodeExpr (.record id fields) = "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," (fields.map encodeExpr) ++ "]]" := by
  apply congrArg (fun values : List String => "[\"record\"," ++ toString id ++ ",[" ++ String.intercalate "," values ++ "]]")
  induction fields with
  | nil => rfl
  | cons head tail ih =>
    change encodeExpr head :: _ = encodeExpr head :: _
    exact congrArg (List.cons (encodeExpr head)) ih

theorem encode_ret_bytes (e : ScalarExpr) : encode (.ret e) = "[\"ret\"," ++ encodeExpr e ++ "]" := rfl
theorem encode_add_bytes (a b : ScalarExpr) : encode (.add a b) = "[\"add\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_sub_bytes (a b : ScalarExpr) : encode (.sub a b) = "[\"sub\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encode_bind_bytes (ty : Scalar) (value body : Tree) : encode (.bind ty value body) = "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encode body ++ "]" := rfl
theorem encode_branch_bytes (condition : Condition) (yes no : Tree) : encode (.branch condition yes no) = "[\"branch\"," ++ encodeCondition condition ++ "," ++ encode yes ++ "," ++ encode no ++ "]" := rfl
theorem encode_call_bytes (callee : String) (arguments : List ScalarExpr) : encode (.call callee arguments) = "[\"call\",\"" ++ callee ++ "\",[" ++ String.intercalate "," (arguments.map encodeExpr) ++ "]]" := rfl
theorem encodeCondition_atom_bytes (e : ScalarExpr) : encodeCondition (.atom e) = encodeExpr e := rfl
theorem encodeCondition_less_bytes (a b : ScalarExpr) : encodeCondition (.less a b) = "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl
theorem encodeCondition_greater_bytes (a b : ScalarExpr) : encodeCondition (.greater a b) = "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]" := rfl

#print axioms encode_ret_bytes
#print axioms encode_add_bytes
#print axioms encode_sub_bytes
#print axioms encode_bind_bytes
#print axioms encode_branch_bytes
#print axioms encode_call_bytes
#print axioms encodeCondition_atom_bytes
#print axioms encodeCondition_less_bytes
#print axioms encodeCondition_greater_bytes
#print axioms encodeExpr_equal_bytes
#print axioms encodeExpr_different_bytes
#print axioms encodeExpr_less_bytes
#print axioms encodeExpr_greater_bytes
#print axioms encodeExpr_not_bytes
#print axioms encodeExpr_field_bytes
#print axioms encodeExpr_record_bytes
end AeneasScalar

/- Change only the term representation of string literals. `MVarId.change`
checks definitional equality, so the original String proposition, including its
include_str target, remains the proposition checked by the kernel. -/
namespace AeneasByteProof
open Lean Meta Elab Tactic
private def literalChars : TacticM Unit := do
  let goal ← getMainGoal
  let normalized ← transform (← goal.getType) (pre := fun expression => do
    match expression with
    | .lit (.strVal text) =>
      let chars ← mkListLit (mkConst ``Char) (text.toList.map toExpr)
      return .done (mkApp (mkConst ``String.ofList) chars)
    | _ => return .continue)
  replaceMainGoal [← goal.change normalized]
private def finishString : TacticM Unit := do
  literalChars
  evalTactic (← `(tactic| apply String.toList_inj.mp))
  evalTactic (← `(tactic| simp only [String.toList_append, String.toList_intercalate,
    String.toList_ofList, List.map, Bool.false_eq_true, ite_false, ite_true]))
  for goal in ← getGoals do
    goal.withContext do goal.refl
  setGoals []
elab "byte_string_prepare" : tactic => literalChars
elab "byte_string_finish" : tactic => finishString
elab "byte_node" rule:ident "[" children:ident,* "]" : tactic => do
  evalTactic (← `(tactic| conv_lhs => rw [$rule:ident]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| conv_lhs => try simp only [List.map, AeneasScalar.encodeScalar, $[$children:ident],*]))
  unless (← getGoals).isEmpty do finishString
end AeneasByteProof
