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

/- A loop can leave by a break, return or earlier failure, or reach a witnessed
   panic either before a back edge or after a break. The state includes the
   observable prefix. A bounded observation of a continuing loop is distinct
   from every terminal outcome. This model assumes the other edges agree. -/
inductive Edge (σ α β : Type) where
  | next (state : σ)
  | done (outcome : Except α (List β))
  | panic (before : Except α (List β)) (message : String)

inductive Observation (σ α β : Type) where
  | pending (state : σ)
  | returned (outcome : Except α (List β))
  | stopped (outcome : Except α (List β × Trap))

variable {σ α β : Type}

def observe (step : σ → Edge σ α β)
    (stop : Except α (List β) → String → Except α (List β × Trap)) :
    Nat → σ → Observation σ α β
  | 0, s => .pending s
  | n + 1, s =>
    match step s with
    | .next t => observe step stop n t
    | .done result => .returned result
    | .panic before msg => .stopped (stop before msg)

theorem witnessed_edges_agree (step : σ → Edge σ α β) (n : Nat) (s : σ) :
    observe step (fun before msg => source before msg []) n s =
    observe step (fun before _ => lowered before) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe, observe]
    cases step s with
    | next t => exact ih t
    | done _ => rfl
    | panic before msg => exact congrArg Observation.stopped (erases_literal_and_empty_cleanup before msg)

theorem panic_has_no_successor (step : σ → Edge σ α β) (n : Nat) (s : σ)
    (before : Except α (List β)) (msg : String) (h : step s = .panic before msg) :
    observe step (fun v _ => lowered v) (n + 1) s = .stopped (lowered before) := by
  simp only [observe, h]

end LlbcLiteralPanic
#print axioms LlbcLiteralPanic.erases_literal_and_empty_cleanup
#print axioms LlbcLiteralPanic.preserves_earlier_failure
#print axioms LlbcLiteralPanic.witnessed_edges_agree
#print axioms LlbcLiteralPanic.panic_has_no_successor
