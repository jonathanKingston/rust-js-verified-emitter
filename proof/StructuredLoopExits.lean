/- Per-iteration control laws. The state includes the trace and all externally
observable data. The new private flag is separate from the old locals. -/
namespace StructuredLoopExits

inductive Exit (σ : Type) where
  | next (state : σ)
  | leave (state : σ)
  | again (state : σ)
  | outer (state : σ)
  | returned (state : σ)
  | stopped (state : σ) (errorId : Nat)

open Exit
variable {σ : Type}

def follow (tail : σ → Exit σ) : Exit σ → Exit σ
  | next s => tail s
  | other => other

theorem distribute (cond : Bool) (a b tail : σ → Exit σ) (s : σ) :
    follow tail ((if cond then a else b) s) =
    (if cond then follow tail (a s) else follow tail (b s)) := by
  cases cond <;> rfl

/-- Both normal exit and early return end the loop. Only normal exit
executes the old cleanup tail. That tail must return or stop. -/
def source (cleanup : σ → Exit σ) : Exit σ → Exit σ
  | leave s => cleanup s
  | other => other

def endLoop : Exit σ → Exit σ
  | leave s => returned s
  | other => other

def beforeExit (cleanup : σ → Exit σ) : Exit σ → Exit σ
  | returned s => leave s
  | leave s =>
    match cleanup s with
    | returned t => leave t
    | other => other
  | other => other

theorem preserveReturn (cleanup : σ → Exit σ)
    (terminal : ∀ s, (∃ t, cleanup s = returned t) ∨ (∃ t e, cleanup s = stopped t e))
    (path : Exit σ) :
    endLoop (beforeExit cleanup path) = source cleanup path := by
  cases path with
  | leave s =>
    rcases terminal s with ⟨t,h⟩ | ⟨t,e,h⟩ <;> simp [beforeExit, source, h, endLoop]
  | _ => rfl

def project : Exit σ → Exit σ × Bool
  | outer s => (leave s, true)
  | other => (other, false)

def route (rest : σ → Exit σ) : Exit σ × Bool → Exit σ
  | (leave s, true) => again s
  | (leave s, false) => rest s
  | (other, _) => other

def nested (rest : σ → Exit σ) : Exit σ → Exit σ
  | outer s => again s
  | leave s => rest s
  | other => other

theorem privateFlag (rest : σ → Exit σ) (path : Exit σ) :
    route rest (project path) = nested rest path := by
  cases path <;> rfl

end StructuredLoopExits
