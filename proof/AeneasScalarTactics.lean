import AeneasScalar
import Lean

/- Proof construction only: simplification followed by definitional equality on
remaining goals. Every constructed term is checked by Lean's kernel. -/
open Lean Elab Tactic Meta
elab "scalar_finish" "[" decls:ident,* "]" : tactic => do
  evalTactic (← `(tactic| simp [$[$decls:ident],*]))
  for goal in ← getGoals do
    goal.withContext do goal.refl
  setGoals []
