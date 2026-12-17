import SourceAdd32
import ExactChecked

namespace Vetch.Add32SpecFragment
open Vetch.Add32Fragment Vetch.PackedAdd Vetch.ExactAdd32Bridge
open Vetch.SourceAdd32

inductive Completion where
  | returned (n : Float.Model)
  | typeError (message : String)
  deriving DecidableEq

inductive Step where
  | typeofArg (arg : Arg)
  | guardFround (arg : Arg)
  | sameValue (arg : Arg)
  | throwTypeError
  | readArg (arg : Arg)
  | numberAdd
  | resultFround
  | returnNumber
  deriving DecidableEq

/-- This fragment uses a single Number NaN representation. Numeric packed equality
is SameValue on this carrier: NaN agrees with itself and signed zeros differ.
A foreign adapter must map all ECMAScript NaNs to that one representation. -/
def numericSameValue (x y : Float.Model) : Bool := decide (x = y)

def numberFround (x : Float.Model) : Float.Model := widenPacked (narrowPacked x)

def guardSteps (arg : Arg) (v : Input) : Bool × List Step :=
  match v with
  | .nonNumber => (false, [.typeofArg arg])
  | .number x =>
    (numericSameValue x (numberFround x), [.typeofArg arg, .guardFround arg, .sameValue arg])

def args (a b : Input) : Arg → Input
  | .left => a
  | .right => b

def runGuards (arg : Arg → Input) : List Guard → Bool × List Step
  | [] => (true, [])
  | .typeofNumberAndSameAsFround i :: rest =>
    let (ok, steps) := guardSteps i (arg i)
    if ok then
      let (accepted, later) := runGuards arg rest
      (accepted, steps ++ later)
    else (false, steps ++ [.throwTypeError])

/-- Only the Number branch of + occurs. The validated let-bindings are
represented by reads of the two already-copied parameters. -/
def numberExpr (a b : Float.Model) : Expr → Float.Model × List Step
  | .param arg => (getArg a b arg, [.readArg arg])
  | .numberAdd l r =>
    let (x, left) := numberExpr a b l
    let (y, right) := numberExpr a b r
    (Float.Model.add x y, left ++ right ++ [.numberAdd])
  | .fround e =>
    let (x, steps) := numberExpr a b e
    (numberFround x, steps ++ [.resultFround])

def expectedTypeError := "Expected an f32 Number"

/-- Fixed pristine fragment semantics: references to Math.fround, Object.is
and TypeError denote only the built-in operations defined here. There is
no mutable global environment or caller-supplied evaluator. -/
def runModule (m : Module) (a b : Input) : Completion × List Step :=
  let (ok, guards) := runGuards (args a b) m.guards
  if ok then
    match a, b with
    | .number x, .number y =>
      let (z, steps) := numberExpr x y m.result
      (.returned z, guards ++ steps ++ [.returnNumber])
    | _, _ => (.typeError expectedTypeError, guards ++ [.throwTypeError])
  else (.typeError expectedTypeError, guards)

def runSource (src : String) (a b : Input) : Option (Completion × List Step) :=
  (check src).map (fun m => runModule m a b)

def Completion.toNumeric : Completion → Option Float.Model
  | .returned n => some n
  | .typeError _ => none

theorem guard_same (arg : Arg) (v : Input) :
    (guardSteps arg v).1 = accepts v := by
  cases v with
  | nonNumber => rfl
  | number n =>
    change decide (n = numberFround n) = decide (n = roundNumber n)
    rw [denotation_fround]
    rfl

theorem expr_same (a b : Float.Model) (e : Expr) :
    (numberExpr a b e).1 = eval a b e := by
  induction e with
  | param => rfl
  | numberAdd l r hl hr => simp [numberExpr, eval, hl, hr]
  | fround e he => simp [numberExpr, eval, he, numberFround, denotation_fround]

theorem module_numeric (a b : Input) :
    (runModule guardedAdd a b).1.toNumeric = evaluate guardedAdd a b := by
  have guard (x : Float.Model) :
      numericSameValue x (numberFround x) = decide (x = roundNumber x) :=
    guard_same .left (.number x)
  have rounded (x : Float.Model) : numberFround x = roundNumber x :=
    (denotation_fround x).symm
  cases a with
  | nonNumber => rfl
  | number x =>
    by_cases hx : decide (x = roundNumber x) = true
    · cases b with
      | nonNumber =>
        simp [runModule, guardedAdd, runGuards, args, guardSteps, guard,
          evaluate, accepts, hx, Completion.toNumeric]
      | number y =>
        by_cases hy : decide (y = roundNumber y) = true <;>
          simp [runModule, guardedAdd, runGuards, args, guardSteps, guard,
            evaluate, accepts, hx, hy, Completion.toNumeric, numberExpr, eval, getArg]; rw [rounded]
    · cases b <;> simp [runModule, guardedAdd, runGuards, args, guardSteps, guard,
        evaluate, accepts, hx, Completion.toNumeric]

theorem left_short_circuits (b : Input) :
    runSource exact .nonNumber b =
      some (.typeError expectedTypeError, [.typeofArg .left, .throwTypeError]) := by
  simp [runSource, Vetch.ExactArtifact.exact_recognized]
  rfl

theorem admits_widened_left (a : Float32.Model) :
    numericSameValue (widenPacked a) (numberFround (widenPacked a)) = true :=
  (guard_same .left (.number (widenPacked a))).trans (guard_accept a)

theorem right_short_circuits (a : Float32.Model) :
    runSource exact (.number (widenPacked a)) .nonNumber =
      some (.typeError expectedTypeError,
        [.typeofArg .left, .guardFround .left, .sameValue .left, .typeofArg .right, .throwTypeError]) := by
  simp [runSource, Vetch.ExactArtifact.exact_recognized, runModule, guardedAdd, runGuards, args,
    guardSteps, admits_widened_left]

def successTrace : List Step :=
  [.typeofArg .left, .guardFround .left, .sameValue .left,
   .typeofArg .right, .guardFround .right, .sameValue .right,
   .readArg .left, .readArg .right, .numberAdd, .resultFround, .returnNumber]

theorem source_and_completion (a b : Float32.Model) :
    ∃ n : Float32.Model, F32Add.add32 a b = .ok n ∧
      runSource exact (.number (widenPacked a)) (.number (widenPacked b)) =
        some (.returned (widenPacked n), successTrace) := by
  refine ⟨Float32.Model.add a b, source_add a b, ?_⟩
  simp [runSource, Vetch.ExactArtifact.exact_recognized, runModule, guardedAdd, runGuards, args,
    guardSteps, admits_widened_left, numberExpr, getArg, successTrace]
  rw [numberFround, packed_add]

#print axioms module_numeric
#print axioms left_short_circuits
#print axioms right_short_circuits
#print axioms source_and_completion
end Vetch.Add32SpecFragment
