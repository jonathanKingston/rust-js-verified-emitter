import AeneasScalar
import Lean

/- Proof construction only: simplification followed by definitional equality on
remaining goals. Every constructed term is checked by Lean's kernel. -/
open Lean Elab Tactic Meta
elab "scalar_finish" "[" decls:ident,* "]" : tactic => do
  evalTactic (← `(tactic| simp [$[$decls:ident],*]))
  for goal in ← getGoals do
    goal.withContext do
      try goal.refl
      catch _ =>
        let remaining ← goal.apply (mkConst ``Iff.rfl)
        unless remaining.isEmpty do throwError "unresolved scalar equivalence"
  setGoals []

/- Discover auxiliary names from the elaborated declaration rather than baking
compiler-generated spellings into certificates. Delta expansion changes only
by definitional equality; the kernel checks the resulting proof term. -/
elab "scalar_expand_matchers" root:ident : tactic => do
  let rootName ← realizeGlobalConstNoOverloadWithInfo root
  let info ← getConstInfo rootName
  let some value := info.value? | throwError "expected scalar definition"
  let mut matchers := #[]
  for declName in value.getUsedConstants do
    if (← getMatcherInfo? declName).isSome then matchers := matchers.push declName
  if matchers.isEmpty then throwError "no scalar matchers found"
  deltaTarget #[rootName]
  deltaTarget matchers
