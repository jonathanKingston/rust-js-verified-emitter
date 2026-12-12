import JsCore

/-!
# Scalar trees

`Tree` is a small first-order language of checked `u32` arithmetic,
comparisons and branches: the scalar subset of the trees Aeneas exports
(`AeneasScalar.Tree`), with its semantics `evalT`. The symbolic executor in
`JsCoreSym.lean` computes such a tree from an emitted JavaScript export, and
`JsCoreSymSound.lean` proves the export behaves as the tree.
-/
namespace JsCore.Scalar
open JsCore

def u32Max : Int := 4294967295

/-! ## Scalar trees -/

inductive Ty where
  | u32 | bool
  deriving DecidableEq, Repr

inductive SExpr where
  | param (index : Nat)
  | local (index : Nat)
  | lit (value : Nat)
  | boolean (value : Bool)
  | less (left right : SExpr)
  | greater (left right : SExpr)
  | lessEq (left right : SExpr)
  | greaterEq (left right : SExpr)
  | equal (left right : SExpr)
  | different (left right : SExpr)
  | not (value : SExpr)
  deriving DecidableEq, Repr

inductive Cond where
  | atom (value : SExpr)
  | less (left right : SExpr)
  | greater (left right : SExpr)
  deriving DecidableEq, Repr

def Cond.expr : Cond → SExpr
  | .atom e => e
  | .less a b => .less a b
  | .greater a b => .greater a b

inductive Op where
  | add | sub
  deriving DecidableEq, Repr

inductive Tree where
  | ret (value : SExpr)
  | arith (op : Op) (left right : SExpr)
  | branch (cond : Cond) (yes no : Tree)
  /-- Evaluate a checked operation and bind its result as the next local. -/
  | bind (op : Op) (left right : SExpr) (body : Tree)
  | panic
  deriving DecidableEq, Repr

/-! ## Tree semantics -/

def hasTy : Value → Ty → Prop
  | .num n, .u32 => 0 ≤ n ∧ n ≤ u32Max
  | .bool _, .bool => True
  | _, _ => False

def compareNum (op : Int → Int → Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (op x y))
  | _, _ => none

def equalValues (same : Bool) : Option Value → Option Value → Option Value
  | some (.num x), some (.num y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | some (.bool x), some (.bool y) => some (.bool (if same then decide (x = y) else decide (x ≠ y)))
  | _, _ => none

def evalE (params locals : List Value) : SExpr → Option Value
  | .param i => params[i]?
  | .local i => locals[i]?
  | .lit n => if (n : Int) ≤ u32Max then some (.num n) else none
  | .boolean b => some (.bool b)
  | .less a b => compareNum (fun x y => decide (x < y)) (evalE params locals a) (evalE params locals b)
  | .greater a b => compareNum (fun x y => decide (x > y)) (evalE params locals a) (evalE params locals b)
  | .lessEq a b => compareNum (fun x y => decide (x ≤ y)) (evalE params locals a) (evalE params locals b)
  | .greaterEq a b => compareNum (fun x y => decide (x ≥ y)) (evalE params locals a) (evalE params locals b)
  | .equal a b => equalValues true (evalE params locals a) (evalE params locals b)
  | .different a b => equalValues false (evalE params locals a) (evalE params locals b)
  | .not a => match evalE params locals a with
    | some (.bool b) => some (.bool !b)
    | _ => none

inductive Outcome where
  | ok (value : Value)
  | panic
  | stuck
  deriving Repr

def Op.apply : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y

/-- Checked `u32` arithmetic: an out-of-range result is a Rust panic. -/
def checked (op : Op) : Option Value → Option Value → Outcome
  | some (.num x), some (.num y) =>
    if 0 ≤ x ∧ x ≤ u32Max ∧ 0 ≤ y ∧ y ≤ u32Max then
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y)) else .panic
    else .stuck
  | _, _ => .stuck

def evalT (params : List Value) : List Value → Tree → Outcome
  | locals, .ret e => match evalE params locals e with
    | some v => .ok v
    | none => .stuck
  | locals, .arith op a b => checked op (evalE params locals a) (evalE params locals b)
  | locals, .branch c yes no => match evalE params locals c.expr with
    | some (.bool true) => evalT params locals yes
    | some (.bool false) => evalT params locals no
    | _ => .stuck
  | locals, .bind op a b body => match checked op (evalE params locals a) (evalE params locals b) with
    | .ok v => evalT params (locals ++ [v]) body
    | .panic => .panic
    | .stuck => .stuck
  | _, .panic => .panic

end JsCore.Scalar
