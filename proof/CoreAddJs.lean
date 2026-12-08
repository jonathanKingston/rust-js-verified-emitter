import CoreScalar

/- An abstract straight-line lowering model, not the actual Rust/Oxc AST or
   ECMAScript. Native Number, name mapping, printer and exception bridges remain open. -/
namespace CoreAddJs
open CoreScalar

def limit : Nat := 4294967296

def helper (a b : Nat) : Outcome :=
  let sum := a + b
  if sum > 4294967295 then .error .overflow else .ok sum

theorem helper_agrees (a b : Nat) : helper a b = CoreScalar.add limit a b := by
  unfold helper CoreScalar.add CoreScalar.bounded limit
  dsimp only
  split <;> split <;> first | rfl | (exfalso; omega)

theorem operand_sum_within_exact_number_range {a b : Nat}
    (ha : a < limit) (hb : b < limit) : a + b < 9007199254740992 := by
  unfold limit at ha hb
  omega

theorem helper_success_range {a b result : Nat}
    (h : helper a b = .ok result) : result < limit := by
  rw [helper_agrees] at h
  exact CoreScalar.add_preserves_range h

/- The indices in this model are environment-list positions. Actual Core IR IDs
   and hygienic JS Symbols require their own mapping theorem. -/
inductive Source where
  | literal (value : Nat)
  | copy (index : Nat)
  | add (left right : Nat)
  deriving Repr
inductive Target where
  | constant (value : Nat)
  | reference (index : Nat)
  | callHelper (left right : Nat)
  deriving Repr

def lower : Source → Target
  | .literal n => .constant n
  | .copy i => .reference i
  | .add left right => .callHelper left right

def read (env : List Nat) (index : Nat) : Outcome :=
  match env[index]? with
  | some value => .ok value
  | none => .error .explicit

def evalSource (env : List Nat) : Source → Outcome
  | .literal n => .ok n
  | .copy i => read env i
  | .add left right => do
    let a ← read env left
    let b ← read env right
    CoreScalar.add limit a b

def evalTarget (env : List Nat) : Target → Outcome
  | .constant n => .ok n
  | .reference i => read env i
  | .callHelper left right => do
    let a ← read env left
    let b ← read env right
    helper a b

theorem instruction_lowering (env : List Nat) (instruction : Source) :
    evalTarget env (lower instruction) = evalSource env instruction := by
  cases instruction <;> simp [lower, evalSource, evalTarget, helper_agrees]

def runSource : List Source → List Nat → Except Trap (List Nat)
  | [], env => .ok env
  | instruction :: rest, env => do
    let value ← evalSource env instruction
    runSource rest (env ++ [value])

def runTarget : List Target → List Nat → Except Trap (List Nat)
  | [], env => .ok env
  | instruction :: rest, env => do
    let value ← evalTarget env instruction
    runTarget rest (env ++ [value])

theorem ordered_lowering (instructions : List Source) (env : List Nat) :
    runTarget (instructions.map lower) env = runSource instructions env := by
  induction instructions generalizing env with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [List.map_cons, runTarget, runSource, instruction_lowering]
    cases evalSource env instruction <;> simp_all

def returnSource (instructions : List Source) (env : List Nat) (result : Nat) : Outcome := do
  let final ← runSource instructions env
  read final result

def returnTarget (instructions : List Target) (env : List Nat) (result : Nat) : Outcome := do
  let final ← runTarget instructions env
  read final result

theorem function_lowering (instructions : List Source) (env : List Nat) (result : Nat) :
    returnTarget (instructions.map lower) env result = returnSource instructions env result := by
  simp [returnTarget, returnSource, ordered_lowering]

#print axioms helper_agrees
#print axioms operand_sum_within_exact_number_range
#print axioms helper_success_range
#print axioms instruction_lowering
#print axioms ordered_lowering
#print axioms function_lowering
end CoreAddJs
