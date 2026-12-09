import Counter
import AeneasScalarTactics
set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std AeneasScalar
namespace AeneasScalarArtifact
def program : Tree := (.branch (.atom (.param 1)) (.branch (.less (.param 0) (.literal ⟨10, by decide⟩)) (.add (.param 0) (.literal ⟨1, by decide⟩)) (.ret (.param 0))) (.branch (.greater (.param 0) (.literal ⟨0, by decide⟩)) (.sub (.param 0) (.literal ⟨1, by decide⟩)) (.ret (.param 0))))
theorem source_eq (p0 : U32) (p1 : Bool) :
  eval program [Value.uint p0,Value.boolean p1] =
    (do return Value.uint (← _root_.CounterModel.update_count p0 p1)) := by
  cases p1 <;> by_cases h0 : (p0.val : Nat) < (10 : Nat) <;> by_cases h1 : (0 : Nat) < (p0.val : Nat) <;> scalar_finish [program, eval, evalAtom, evalCondition, _root_.CounterModel.update_count, pure_tc_eq, bind_tc_eq,h0,h1]
theorem json_matches : document "CounterModel.update_count" [.u32,.bool] .u32 program = include_str "../../dist/counter-aeneas.json" := by rfl
end AeneasScalarArtifact
#print axioms AeneasScalarArtifact.source_eq
