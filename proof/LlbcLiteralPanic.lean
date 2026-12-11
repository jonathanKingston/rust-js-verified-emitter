/- This model observes effects and the public Rust panic token. Formatting the
   literal itself contributes no observable effect. The executable witness must
   establish that unwind contributes none before applying the model. -/
namespace LlbcLiteralPanic

inductive Trap where
  | explicit

def source {α β : Type} (before : Except α (List β)) (_message : String)
    (cleanup : List β) : Except α (List β × Trap) :=
  match before with
  | .ok trace => .ok (trace ++ cleanup, .explicit)
  | .error failure => .error failure

def lowered {α β : Type} : Except α (List β) → Except α (List β × Trap)
  | .ok trace => .ok (trace, .explicit)
  | .error failure => .error failure

theorem erases_literal_and_empty_cleanup {α β : Type} (before : Except α (List β))
    (message : String) : source before message [] = lowered before := by
  cases before <;> simp [source, lowered]

theorem preserves_earlier_failure {α β : Type} (failure : α) (message : String)
    (cleanup : List β) : source (.error failure) message cleanup = .error failure := rfl

end LlbcLiteralPanic
#print axioms LlbcLiteralPanic.erases_literal_and_empty_cleanup
#print axioms LlbcLiteralPanic.preserves_earlier_failure
