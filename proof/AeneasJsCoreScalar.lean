import AeneasScalar
import JsCoreScalarSound

/-!
# From Aeneas scalar trees to the JsCore checker

`toTree` reads the scalar subset of `AeneasScalar.Tree` (the trees exported
from Aeneas models and compiled by the Rust emitter) as a `JsCore.Scalar.Tree`
for the general checker. It refuses everything else.

`implements_of_spec` turns the checker's soundness theorem into a statement
about a model: if the model succeeds with `n` exactly where the tree evaluates
to `n`, the accepted JavaScript export returns `n`.
-/
set_option Aeneas.customDoElab false

namespace AeneasJsCoreScalar
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar

def toExpr : AeneasScalar.ScalarExpr → Option SExpr
  | .param i => some (.param i)
  | .local i => some (.local i)
  | .literal v => some (.lit v.val)
  | .boolean b => some (.boolean b)
  | .less a b => return .less (← toExpr a) (← toExpr b)
  | .greater a b => return .greater (← toExpr a) (← toExpr b)
  | .lessEqual a b => return .lessEq (← toExpr a) (← toExpr b)
  | .greaterEqual a b => return .greaterEq (← toExpr a) (← toExpr b)
  | .equal a b => return .equal (← toExpr a) (← toExpr b)
  | .different a b => return .different (← toExpr a) (← toExpr b)
  | .not a => return .not (← toExpr a)
  | _ => none

def toCond : AeneasScalar.Condition → Option Cond
  | .atom e => return .atom (← toExpr e)
  | .less a b => return .less (← toExpr a) (← toExpr b)
  | .greater a b => return .greater (← toExpr a) (← toExpr b)

def toTree : AeneasScalar.Tree → Option Tree
  | .ret e => return .ret (← toExpr e)
  | .add a b => return .arith .add (← toExpr a) (← toExpr b)
  | .sub a b => return .arith .sub (← toExpr a) (← toExpr b)
  | .branch c yes no => return .branch (← toCond c) (← toTree yes) (← toTree no)
  | .bind .u32 (.add a b) body => return .bind .add (← toExpr a) (← toExpr b) (← toTree body)
  | .bind .u32 (.sub a b) body => return .bind .sub (← toExpr a) (← toExpr b) (← toTree body)
  | .panic => some .panic
  | _ => none

/-- Calling the export runs the model: the model succeeds, and the call
returns its result. -/
def Implements (model : Result U32) (call : Except Fault (Value × Heap)) : Prop :=
  model ⦃ n => ∃ h, call = .ok (.num n.val, h) ⦄

theorem implements_of_spec {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {tree : Tree} (hc : checkExport k prog path exported tys tree = true) (inputs : List Input)
    (typed : allOk (pad tys.length (allocateAll [] inputs).1) tys = true) (fuel : Nat)
    (enough : cost * k + tys.length + 24 ≤ fuel) {model : Result U32}
    (spec : model ⦃ n => evalT (allocateAll [] inputs).1 [] tree = .ok (.num n.val) ⦄) :
    Implements model (callExport fuel prog path exported inputs) := by
  have hr := (checkExport_sound hc inputs fuel enough).1 typed
  unfold Implements
  apply WP.spec_mono spec
  intro n hn
  rw [hn] at hr
  exact hr

end AeneasJsCoreScalar
