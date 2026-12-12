import JsCore

/-!
# A translation validator from scalar trees to JsCore

`Tree` is a small first-order language of checked `u32` arithmetic,
comparisons and branches: the scalar subset of the trees Aeneas exports
(`AeneasScalar.Tree`). `checkExport` decides whether a parsed JavaScript
module implements a tree, following tail calls between functions and
recognising the emitter's checked helpers by their exact shape. Its soundness
theorem `checkExport_sound` is proved once for every module and tree, against
the shared `JsCore` semantics, and covers every argument list a caller can
pass: values of the wrong type are rejected by the entry guards with a thrown
error.

The checker is fail-closed: any statement, expression or helper outside the
recognised forms makes it return `false`.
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

/-! ## Recognising the emitter's helpers -/

def panicStmt : Stmt := .throw (.newError .error [.lit (.str "Rust panic")])

/-- `const s = l op r; if (s <bound>) { throw new Error("Rust panic"); } else {} return s;` -/
def arithBody (op : Op) (l r s : Name) : List Stmt :=
  match op with
  | .add =>
    [.decl true [(s, some (.bin .add (.var l) (.var r)))],
     .branch (.bin .gt (.var s) (.lit (.num 4294967295))) (.block [panicStmt]) (some (.block [])),
     .ret (some (.var s))]
  | .sub =>
    [.decl true [(s, some (.bin .sub (.var l) (.var r)))],
     .branch (.bin .lt (.var s) (.lit (.num 0))) (.block [panicStmt]) (some (.block [])),
     .ret (some (.var s))]

def arithHelper? (fn : Function) : Option (Op × Name × Name × Name) :=
  match fn.params, fn.body with
  | [l, r], [.decl true [(s, some (.bin .add (.var l') (.var r')))],
      .branch (.bin .gt (.var s1) (.lit (.num 4294967295)))
        (.block [.throw (.newError .error [.lit (.str "Rust panic")])]) (some (.block [])),
      .ret (some (.var s2))] =>
    if l' = l ∧ r' = r ∧ s1 = s ∧ s2 = s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r then some (.add, l, r, s) else none
  | [l, r], [.decl true [(s, some (.bin .sub (.var l') (.var r')))],
      .branch (.bin .lt (.var s1) (.lit (.num 0)))
        (.block [.throw (.newError .error [.lit (.str "Rust panic")])]) (some (.block [])),
      .ret (some (.var s2))] =>
    if l' = l ∧ r' = r ∧ s1 = s ∧ s2 = s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r then some (.sub, l, r, s) else none
  | _, _ => none

def throwCtor (ctor : Ctor) (message : String) : Stmt := .throw (.newError ctor [.lit (.str message)])

/-- The `u32` entry guard: `Number.isInteger(v)` and `0 ≤ v ≤ 0xffffffff`. -/
def u32GuardBody (v : Name) : List Stmt :=
  [.branch (.isInteger (.var v))
    (.block [
      .branch (.bin .lt (.var v) (.lit (.num 0))) (.block [throwCtor .rangeError "Expected a Rust u32"]) none,
      .branch (.bin .gt (.var v) (.lit (.num 4294967295))) (.block [throwCtor .rangeError "Expected a Rust u32"]) none])
    (some (.block [throwCtor .rangeError "Expected a Rust u32"]))]

/-- The `bool` entry guard: `typeof v !== "boolean"` throws. -/
def boolGuardBody (v : Name) : List Stmt :=
  [.branch (.bin .strictNe (.typeOf (.var v)) (.lit (.str "boolean")))
    (.block [throwCtor .typeError "Expected a Rust bool"]) none]

def guard? (fn : Function) : Option Ty :=
  match fn.params, fn.body with
  | [v], [.branch (.isInteger (.var v1))
      (.block [
        .branch (.bin .lt (.var v2) (.lit (.num 0)))
          (.block [.throw (.newError .rangeError [.lit (.str "Expected a Rust u32")])]) none,
        .branch (.bin .gt (.var v3) (.lit (.num 4294967295)))
          (.block [.throw (.newError .rangeError [.lit (.str "Expected a Rust u32")])]) none])
      (some (.block [.throw (.newError .rangeError [.lit (.str "Expected a Rust u32")])]))] =>
    if v1 = v ∧ v2 = v ∧ v3 = v then some .u32 else none
  | [v], [.branch (.bin .strictNe (.typeOf (.var v1)) (.lit (.str "boolean")))
      (.block [.throw (.newError .typeError [.lit (.str "Expected a Rust bool")])]) none] =>
    if v1 = v then some .bool else none
  | _, _ => none

/-! ## Symbolic evaluation of JavaScript expressions -/

abbrev Env := List (Name × SExpr × Ty)

def symAtom (env : Env) : Expr → Option (SExpr × Ty)
  | .var x => env.lookup x
  | .lit (.num n) => if 0 ≤ n ∧ n ≤ u32Max then some (.lit n.toNat, .u32) else none
  | .bool b => some (.boolean b, .bool)
  | _ => none

def symCompare (op : BinOp) (a b : SExpr) : Option SExpr :=
  match op with
  | .lt => some (.less a b)
  | .gt => some (.greater a b)
  | .le => some (.lessEq a b)
  | .ge => some (.greaterEq a b)
  | _ => none

def sym (env : Env) : Expr → Option (SExpr × Ty)
  | .bin op a b => do
    let (a, ta) ← symAtom env a
    let (b, tb) ← symAtom env b
    match op with
    | .strictEq => if ta = tb then some (.equal a b, .bool) else none
    | .strictNe => if ta = tb then some (.different a b, .bool) else none
    | op => if ta = .u32 ∧ tb = .u32 then (·, .bool) <$> symCompare op a b else none
  | .not a => do
    let (a, ta) ← symAtom env a
    if ta = .bool then some (.not a, .bool) else none
  | e => symAtom env e

/-! ## The checker -/

def Op.tree (op : Op) (a b : SExpr) : Tree := .arith op a b

/-- `tree` is the checked operation `op` applied to the atoms `args`. -/
def arithMatches (env : Env) (op : Op) (args : List Expr) (tree : Tree) : Bool :=
  match args with
  | [a, b] => match symAtom env a, symAtom env b with
    | some (a, .u32), some (b, .u32) => decide (tree = .arith op a b)
    | _, _ => false
  | _ => false

def checkBody (m : Module) : Nat → Env → Nat → Tree → List Stmt → Bool
  | 0, _, _, _, _ => false
  | k + 1, env, n, tree, body =>
    match body with
    | [.throw (.newError .error [.lit (.str _)])] => decide (tree = .panic)
    | [.branch c (.block yes) (some (.block no))] =>
      match sym env c, tree with
      | some (s, .bool), .branch cond t f =>
        decide (s = cond.expr) && checkBody m k env n t yes && checkBody m k env n f no
      | _, _ => false
    | [.ret (some (.call g args))] =>
      match m.function? g with
      | none => false
      | some fn => match arithHelper? fn with
        | some (op, _) => arithMatches env op args tree
        | none => match args.mapM (symAtom env) with
          | none => false
          | some atoms =>
            fn.params.length == atoms.length && decide (atoms.length ≤ k) &&
            checkBody m k (fn.params.zip atoms) n tree fn.body
    | [.ret (some e)] => match sym env e with
      | some (s, _) => decide (tree = .ret s)
      | none => false
    | .decl true [(x, some (.call g args))] :: rest =>
      !(env.any (·.1 == x)) &&
      match m.function? g with
      | none => false
      | some fn => match arithHelper? fn, args with
        | some (op, _), [a, b] =>
          match symAtom env a, symAtom env b, tree with
          | some (sa, .u32), some (sb, .u32), .bind op' a' b' body =>
            decide (op' = op ∧ a' = sa ∧ b' = sb) &&
            checkBody m k (env ++ [(x, .local n, .u32)]) (n + 1) body rest
          | some (sa, .u32), some (sb, .u32), .arith op' a' b' =>
            decide (op' = op ∧ a' = sa ∧ b' = sb) &&
            match rest with
            | [.ret (some (.var y))] => y == x
            | _ => false
          | _, _, _ => false
        | _, _ => false
    | .decl true [(x, some e)] :: rest =>
      !(env.any (·.1 == x)) &&
      match sym env e with
      | some entry => checkBody m k (env ++ [(x, entry)]) n tree rest
      | none => false
    | _ => false

/-- Every parameter is checked by its guard, in order. -/
def checkGuards (m : Module) : List Name → List Ty → List Stmt → Option (List Stmt)
  | [], [], rest => some rest
  | p :: ps, t :: ts, .eval (.call g [.var p']) :: rest =>
    match m.function? g with
    | some fn => if p' = p ∧ guard? fn = some t then checkGuards m ps ts rest else none
    | none => none
  | _, _, _ => none

/-- Parameter `i` and onward, bound to the tree's parameters. -/
def initialEnv : Nat → List Name → List Ty → Env
  | i, p :: ps, t :: ts => (p, .param i, t) :: initialEnv (i + 1) ps ts
  | _, _, _ => []

/-- The module at `path` exports `exported`, whose function guards its
parameters to `tys` and then implements `tree`. -/
def checkExport (fuel : Nat) (p : Program) (path : String) (exported : Name)
    (tys : List Ty) (tree : Tree) : Bool :=
  match p.lookup path with
  | none => false
  | some m => match m.exports.find? (·.2 == exported) with
    | none => false
    | some (localName, _) => match m.function? localName with
      | none => false
      | some fn =>
        fn.params.length == tys.length && distinct fn.params &&
        match checkGuards m fn.params tys fn.body with
        | some rest => checkBody m fuel (initialEnv 0 fn.params tys) 0 tree rest
        | none => false

end JsCore.Scalar
