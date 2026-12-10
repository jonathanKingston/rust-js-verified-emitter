import AeneasCalls
import AeneasLoopResult
set_option Aeneas.customDoElab false

/- This bridge uses the canonical functional IR evaluator, not a replacement
loop implementation. An exporter must prove its initial read, step equation and
codec obligations before using it for a generated source certificate. It does
not prove the Rust/Core lowering or native JavaScript execution. -/
namespace AeneasFunctionalLoops
open Aeneas Aeneas.Std AeneasScalar

theorem loop_source {A R : Type} (calls : CallResolver) (params locals : List Value)
    (result : Scalar) (states : List Scalar) (initial : List ScalarExpr) (body : LoopStep)
    (state : A → List Value) (encode : R → Value) (decode : Value → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r)
    (sound : ∀ value r, decode value = some r → encode r = value)
    (source : A → Result (ControlFlow A R)) (start : A)
    (read : evalArguments params locals initial = some (state start))
    (steps : ∀ current, evalStepCalls calls params (locals ++ state current) body =
      Aeneas.Std.bind (source current)
        (fun outcome => .ok (AeneasLoopResult.mapControl state encode outcome))) :
    evalCalls calls params locals (.loop result states initial body) =
      AeneasLoopResult.mapResult encode (Aeneas.Std.loop source start) := by
  simp only [evalCalls, read]
  exact AeneasLoopResult.state_result_encoding state encode decode roundtrip sound
    source (fun current => evalStepCalls calls params (locals ++ current) body) steps start

theorem continuation_reads_once (calls : CallResolver) (params locals values : List Value)
    (arguments : List ScalarExpr) (read : evalArguments params locals arguments = some values) :
    evalStepCalls calls params locals (.cont arguments) = .ok (.cont values) := by
  simp only [evalStepCalls, read]

theorem step_failure_skips_continuation (calls : CallResolver) (params locals : List Value)
    (ty : Scalar) (body : LoopStep) :
    evalStepCalls calls params locals (.bind ty .panic body) = .fail .panic := by
  simp [evalStepCalls, evalCalls, bind_tc_eq]

#print axioms loop_source
#print axioms continuation_reads_once
#print axioms step_failure_skips_continuation
end AeneasFunctionalLoops
