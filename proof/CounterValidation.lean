import Counter
import Bounded

/-!
A deliberately small, fail-closed translation validator. The accepted syntax is
line-oriented JavaScript with explicit semicolons; preserving line boundaries
avoids treating `return\nx` as `return x`. The interpreter models checked-u32
helpers, ordinary own data properties and fresh objects, not all ECMAScript.
-/
set_option Aeneas.customDoElab false

namespace CounterValidation
open Aeneas Aeneas.Std

inductive Atom where
  | local (id : Nat)
  | lit (value : Nat)
  | undef
  deriving BEq, Repr

inductive Expr where
  | atom (value : Atom)
  | field (object : Nat)
  | record (value : Atom)
  deriving BEq, Repr

inductive Place where
  | local (id : Nat)
  | field (object : Nat)
  deriving BEq, Repr

inductive Target where
  | add | sub | lt | gt
  | fn (id : Nat)
  deriving BEq, Repr

inductive Stmt where
  | declare (ids : List Nat)
  | checkU32 (id : Nat)
  | checkBool (id : Nat)
  | assign (dest : Place) (value : Expr)
  | call (dest : Nat) (target : Target) (args : List Atom)
  | branch (cond : Nat) (yes no : List Stmt)
  | ret (value : Atom)
  deriving BEq, Repr

structure Function where
  id : Nat
  params : List Nat
  body : List Stmt
  deriving BEq, Repr

structure Module where
  functions : List Function
  update : Nat
  updateMut : Nat
  deriving BEq, Repr

/- The exact accepted import/guard definitions. Their behavior on valid inputs
is represented by the interpreter's checks and primitive contracts below. -/
def preamble : String := "// Generated from Charon LLBC.\nimport { addU32 as $add, subU32 as $sub, ltU32 as $lt, gtU32 as $gt } from \"./scalar.mjs\";\n\nfunction $bool(value) {\n  if (typeof value !== \"boolean\") throw new TypeError(\"Expected a Rust bool\");\n}\n\nfunction $u32(value) {\n  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {\n    throw new RangeError(\"Expected a Rust u32\");\n  }\n}\n\n"

/- Lists keep proof-producing evaluation small; repeated String.replace calls
would construct large proofs about UTF-8 slices for every punctuation mark. -/
def lexLine : List Char → List Char → List (List Char) → List (List Char)
  | [], current, out =>
      (if current.isEmpty then out else current.reverse :: out).reverse
  | c :: rest, current, out =>
      if c == ' ' || c == '\t' then
        lexLine rest [] (if current.isEmpty then out else current.reverse :: out)
      else if ['(', ')', '{', '}', ',', ';', '=', '.', ':'].contains c then
        let out := if current.isEmpty then out else current.reverse :: out
        lexLine rest [] ([c] :: out)
      else lexLine rest (c :: current) out

def digits : List Char → Nat → Option Nat
  | [], n => some n
  | c :: rest, n =>
      if '0' ≤ c ∧ c ≤ '9' then digits rest (n * 10 + (c.toNat - '0'.toNat)) else none

def decimal (text : List Char) : Option Nat :=
  match text with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | _ => digits text 0

def named (stem text : List Char) : Option Nat :=
  if text.take stem.length == stem then decimal (text.drop stem.length) else none

def varId := named ['v']
def functionId := named ['$', 'f']

def atom (text : List Char) : Option Atom :=
  if text == ['u', 'n', 'd', 'e', 'f', 'i', 'n', 'e', 'd'] then some .undef
  else (Atom.local <$> varId text).orElse (fun _ => Atom.lit <$> decimal text)

def commaList (parse : List Char → Option α) : List (List Char) → Option (List α)
  | [] => some []
  | [x] => return [← parse x]
  | x :: [','] :: rest => do
      if rest.isEmpty then none else return (← parse x) :: (← commaList parse rest)
  | _ => none

def expression : List (List Char) → Option Expr
  | [x] => Expr.atom <$> atom x
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Expr.field <$> varId v
  | [['{'], ['c', 'o', 'u', 'n', 't'], [':'], x, ['}']] => Expr.record <$> atom x
  | _ => none

def place : List (List Char) → Option Place
  | [v] => Place.local <$> varId v
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Place.field <$> varId v
  | _ => none

def target (text : List Char) : Option Target :=
  match text with
  | ['$', 'a', 'd', 'd'] => some .add
  | ['$', 's', 'u', 'b'] => some .sub
  | ['$', 'l', 't'] => some .lt
  | ['$', 'g', 't'] => some .gt
  | _ => Target.fn <$> functionId text

def assignment (lhs rhs : List (List Char)) : Option Stmt := do
  let dest ← place lhs
  match rhs with
  | callee :: ['('] :: args =>
      let .local id := dest | none
      if args.getLast? != some [')'] then none
      else return .call id (← target callee) (← commaList atom args.dropLast)
  | _ => return .assign dest (← expression rhs)

def simple : List (List Char) → Option Stmt
  | ['$', 'u', '3', '2'] :: ['('] :: v :: [[')'], [';']] => Stmt.checkU32 <$> varId v
  | ['$', 'b', 'o', 'o', 'l'] :: ['('] :: v :: [[')'], [';']] => Stmt.checkBool <$> varId v
  | [['r', 'e', 't', 'u', 'r', 'n'], x, [';']] => Stmt.ret <$> atom x
  | ['l', 'e', 't'] :: rest => do
      if rest.getLast? != some [';'] then none
      else Stmt.declare <$> commaList varId rest.dropLast
  | ts => do
      if ts.getLast? != some [';'] then none else
      match List.splitOn ['='] ts.dropLast with
      | [lhs, rhs] => assignment lhs rhs
      | _ => none

/- Each recursive parser consumes fuel and returns the entire unconsumed suffix.
No unknown statement, suffix, duplicate module or top-level effect is skipped. -/
def parseBlock : Nat → List (List (List Char)) → Option (List Stmt × List (List (List Char)))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest => do
      if line == [['}']] || line == [['}'], ['e', 'l', 's', 'e'], ['{']] then
        return ([], line :: rest)
      else
        let (statement, rest) ← match line with
          | [['i', 'f'], ['('], cond, [')'], ['{']] => do
              let (yes, middle) ← parseBlock fuel rest
              let [['}'], ['e', 'l', 's', 'e'], ['{']] :: middle := middle | none
              let (no, ending) ← parseBlock fuel middle
              let [['}']] :: ending := ending | none
              pure (Stmt.branch (← varId cond) yes no, ending)
          | _ => pure (← simple line, rest)
        let (tail, rest) ← parseBlock fuel rest
        return (statement :: tail, rest)

def parseFunctions : Nat → List (List (List Char)) → Option Module
  | 0, _ => none
  | fuel + 1, line :: rest => do
      match line with
      | [['e', 'x', 'p', 'o', 'r', 't'], ['{'], free, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e'], [','], mutable, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e', '_', 'm', 'u', 't'], ['}'], [';']] =>
          if rest.isEmpty then return ⟨[], ← functionId free, ← functionId mutable⟩ else none
      | ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n'] :: callee :: ['('] :: args =>
          if args.drop (args.length - 2) != [[')'], ['{']] then none else
          let params ← commaList varId (args.take (args.length - 2))
          let (body, rest) ← parseBlock (fuel + 1) rest
          let [['}']] :: rest := rest | none
          let tail ← parseFunctions fuel rest
          return { tail with functions := ⟨← functionId callee, params, body⟩ :: tail.functions }
      | _ => none
  | _ + 1, [] => none

def parseChars (chars : List Char) : Option Module := do
  let header := preamble.toList
  if chars.take header.length != header then none else
  let lines := (List.splitOn '\n' (chars.drop header.length)).map
    (fun line => lexLine line [] []) |>.filter (! ·.isEmpty)
  parseFunctions (lines.length + 1) lines

def parseModule (text : String) : Option Module := parseChars text.toList

/- Reference AST. Acceptance requires AST equality, but soundness comes from
the interpreter proof, not from assuming this AST implements the model. -/
open Atom Expr Place Target Stmt in
def expected : Module := ⟨[
  ⟨20, [1, 2], [
    .checkU32 1, .checkBool 2, .declare [0,3,4,5,6,7,8,9,10,11],
    .assign (.local 3) (.atom (.local 2)),
    .branch 3 [] [
      .assign (.local 9) (.atom (.local 1)), .call 8 .gt [.local 9, .lit 0],
      .branch 8 [
        .assign (.local 10) (.atom (.local 1)), .call 11 .sub [.local 10, .lit 1],
        .assign (.local 0) (.atom (.local 11))
      ] [.assign (.local 0) (.atom (.local 1))], .ret (.local 0)],
    .assign (.local 5) (.atom (.local 1)), .call 4 .lt [.local 5, .lit 10],
    .branch 4 [
      .assign (.local 6) (.atom (.local 1)), .call 7 .add [.local 6, .lit 1],
      .assign (.local 0) (.atom (.local 7))
    ] [.assign (.local 0) (.atom (.local 1))], .ret (.local 0)]⟩,
  ⟨21, [1, 2], [
    .checkU32 1, .checkBool 2, .declare [0,3,4,5,6,7],
    .assign (.local 4) (.atom (.local 1)), .assign (.local 3) (.record (.local 4)),
    .assign (.local 6) (.atom (.local 3)), .assign (.local 7) (.atom (.local 2)),
    .call 5 (.fn 27) [.local 6, .local 7],
    .assign (.local 0) (.field 3), .ret (.local 0)]⟩,
  ⟨27, [1, 2], [
    .declare [0,3,4,5], .assign (.local 4) (.field 1),
    .assign (.local 5) (.atom (.local 2)), .call 3 (.fn 20) [.local 4, .local 5],
    .assign (.field 1) (.atom (.local 3)), .assign (.local 0) (.atom .undef),
    .ret (.local 0)]⟩], 20, 21⟩

inductive Value where
  | num (n : U32)
  | bool (b : Bool)
  | ref (address : Nat)
  | undef

structure State where
  locals : Nat → Value := fun _ => .undef
  heap : List Value := []

def put (s : State) (id : Nat) (v : Value) : State :=
  { s with locals := fun k => if k = id then v else s.locals k }

def prepare (params : List Nat) (args : List Value) (heap : List Value) : State :=
  (params.zip args).foldl (fun s (id, value) => put s id value) { heap := heap }

def evalAtom (s : State) : Atom → Result Value
  | .local id => .ok (s.locals id)
  | .undef => .ok .undef
  | .lit n => if h : n ≤ UScalar.cMax .U32 then .ok (.num (U32.ofNat n h)) else .fail .integerOverflow

def evalExpr (s : State) : Expr → Result (Value × State)
  | .atom a => do return (← evalAtom s a, s)
  | .field id => match s.locals id with
      | .ref address => match s.heap[address]? with
          | some value => .ok (value, s)
          | none => .fail .undef
      | _ => .fail .undef
  | .record a => do
      let v ← evalAtom s a
      return (.ref s.heap.length, { s with heap := s.heap ++ [v] })

def write (s : State) (p : Place) (v : Value) : Result State :=
  match p with
  | .local id => .ok (put s id v)
  | .field id => match s.locals id with
      | .ref address => if address < s.heap.length then
          .ok { s with heap := s.heap.set address v } else .fail .undef
      | _ => .fail .undef

def primitive (t : Target) (args : List Value) : Result Value :=
  match t, args with
  | .add, [.num x, .num y] => do return .num (← x + y)
  | .sub, [.num x, .num y] => do return .num (← x - y)
  | .lt, [.num x, .num y] => .ok (.bool (decide (x < y)))
  | .gt, [.num x, .num y] => .ok (.bool (decide (x > y)))
  | _, _ => .fail .undef

inductive Flow where
  | next
  | returned (v : Value)

def exec : Nat → Module → List Stmt → State → Result (Flow × State)
  | 0, _, _, _ => .fail .maximumSizeExceeded
  | _ + 1, _, [], s => .ok (.next, s)
  | fuel + 1, m, statement :: rest, s => do
      match statement with
      | .declare ids => exec fuel m rest (ids.foldl (fun s id => put s id .undef) s)
      | .checkU32 id => match s.locals id with
          | .num _ => exec fuel m rest s
          | _ => .fail .undef
      | .checkBool id => match s.locals id with
          | .bool _ => exec fuel m rest s
          | _ => .fail .undef
      | .assign dest expr =>
          let (v, s) ← evalExpr s expr
          exec fuel m rest (← write s dest v)
      | .call dest t args =>
          let args ← args.mapM (evalAtom s)
          let (v, heap) ← match t with
            | .fn id => do
                let some f := m.functions.find? (·.id == id) | .fail .undef
                if f.params.length != args.length then .fail .undef else
                let (.returned v, callee) ← exec fuel m f.body (prepare f.params args s.heap)
                  | .fail .undef
                pure (v, callee.heap)
            | _ => do pure (← primitive t args, s.heap)
          exec fuel m rest (put { s with heap := heap } dest v)
      | .branch id yes no =>
          let .bool b := s.locals id | .fail .undef
          let (flow, s) ← exec fuel m (if b then yes else no) s
          match flow with
          | .returned v => pure (.returned v, s)
          | .next => exec fuel m rest s
      | .ret a => return (.returned (← evalAtom s a), s)

def run (m : Module) (id : Nat) (count : U32) (increment : Bool) : Result Value := do
  let some f := m.functions.find? (·.id == id) | .fail .undef
  let (.returned v, _) ← exec 64 m f.body (prepare f.params [.num count, .bool increment] [])
    | .fail .undef
  pure v

def validates (text : String) : Bool := parseModule text == some expected

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem expected_update (count : U32) (increment : Bool) :
    run expected expected.update count increment =
      (do pure (.num (← CounterModel.update_count count increment))) := by
  have b0 : 0 ≤ UScalar.cMax .U32 := by decide
  have b1 : 1 ≤ UScalar.cMax .U32 := by decide
  have b10 : 10 ≤ UScalar.cMax .U32 := by decide
  cases increment <;>
    by_cases below : count.val < 10 <;>
    by_cases above : 0 < count.val <;>
    simp [run, expected, exec, prepare, put, evalAtom, evalExpr, write, primitive,
      CounterModel.update_count, b0, b1, b10,
      pure_tc_eq, bind_tc_eq, below, above]

theorem expected_update_mut (count : U32) (increment : Bool) :
    run expected expected.updateMut count increment =
      (do pure (.num (← CounterModel.update_mut count increment))) := by
  have b0 : 0 ≤ UScalar.cMax .U32 := by decide
  have b1 : 1 ≤ UScalar.cMax .U32 := by decide
  have b10 : 10 ≤ UScalar.cMax .U32 := by decide
  cases increment <;>
    by_cases below : count.val < 10 <;>
    by_cases above : 0 < count.val <;>
    simp [run, expected, exec, prepare, put, evalAtom, evalExpr, write, primitive,
      CounterModel.update_mut, CounterModel.Counter.update, CounterModel.update_count,
      b0, b1, b10, pure_tc_eq, bind_tc_eq, below, above]

def execute (text : String) (mutable : Bool) (count : U32) (increment : Bool) : Result Value :=
  match parseModule text with
  | none => .fail .undef
  | some m => run m (if mutable then m.updateMut else m.update) count increment

theorem certified_update (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) :
    execute text false count increment =
      (do pure (.num (← CounterModel.update_count count increment))) := by
  simpa [execute, parsed] using expected_update count increment

theorem certified_update_mut (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) :
    execute text true count increment =
      (do pure (.num (← CounterModel.update_mut count increment))) := by
  simpa [execute, parsed] using expected_update_mut count increment

theorem certified_bounded (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    execute text true count increment ⦃ value => ∃ n : U32,
      value = Value.num n ∧ n.val ≤ 10 ⦄ := by
  rw [certified_update_mut text parsed]
  step with _root_.update_mut_bounded
  simp_all

end CounterValidation
