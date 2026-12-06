import ScalarEmitter

namespace LlbcCheckedAdd
open ScalarEmitter

inductive Helper where
  | add | sub

def Helper.expression : Helper → Source
  | .add => .add (.input .x) (.input .y)
  | .sub => .sub (.input .x) (.input .y)

def Helper.exportName : Helper → String
  | .add => "addU32"
  | .sub => "subU32"

def Helper.alias : Helper → String
  | .add => "$add"
  | .sub => "$sub"

/-- Selection for the decoded LLBC `Add(Panic)` case with two U32 operands
and a U32 destination. The Rust emitter checks those conditions. -/
def checkedU32Add : Helper := .add

theorem checkedU32Add_selects_add :
    checkedU32Add.expression = .add (.input .x) (.input .y) ∧
    checkedU32Add.exportName = "addU32" ∧ checkedU32Add.alias = "$add" := by
  exact ⟨rfl, rfl, rfl⟩

theorem checkedU32Add_preserves_result (env : Environment) :
    (parseJs 4 (emit checkedU32Add.expression)).map (evalJs env) =
      some (sourceAdd (env .x) (env .y)) := by
  exact emission_correct env checkedU32Add.expression 4 (by decide)

end LlbcCheckedAdd

#print axioms LlbcCheckedAdd.checkedU32Add_preserves_result
