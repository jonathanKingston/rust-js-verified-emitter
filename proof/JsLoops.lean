/-!
A fail-closed parser and abstract interpreter for the structured-loop subset
that the default emitter prints for borrowed byte scanners: labelled `while`
loops, `continue`/`break`, `switch` with literal cases and JavaScript
fall-through, one-armed and two-armed `if`, typed-array `length` and integer
indexing, strict comparisons, `+=` on numbers and the checked-add import.

The accepted syntax is line-oriented with explicit semicolons, like the counter
validator. Locals must be declared before use; an unexpected value shape makes
evaluation stuck instead of guessing a JavaScript coercion. Numbers are exact
naturals, so the interpreter rejects any `+=` result at or above `2^53`.

This file uses only Lean's core library. Program-specific reference ASTs and
their proofs live in separate files.
-/
namespace JsLoops

abbrev Name := List Char

/-- `addU32` from the Lean-generated scalar runtime: checked `u32` addition. -/
inductive Prim where
  | add
  deriving BEq, DecidableEq, Repr

inductive Expr where
  | var (name : Name)
  | lit (value : Nat)
  | length (array : Name)
  | index (array : Name) (offset : Expr)
  | lt (left right : Expr)
  | strictEq (left right : Expr)
  | call (target : Prim) (args : List Expr)
  | record (fields : List (Name × Name))
  deriving BEq, Repr

inductive Stmt where
  | declare (names : List Name)
  | checkBytes (name : Name)
  | checkU32 (name : Name)
  | assign (name : Name) (value : Expr)
  | addAssign (name : Name) (amount : Nat)
  | loop (label : Option Name) (cond : Expr) (body : List Stmt)
  | branch (cond : Expr) (yes no : List Stmt)
  | switch (subject : Expr) (clauses : List (Option Nat × List Stmt))
  | brk
  | cont (label : Option Name)
  | ret (value : Expr)
  deriving BEq, Repr

structure Function where
  name : Name
  params : List Name
  body : List Stmt
  deriving BEq, Repr

structure Module where
  functions : List Function
  /-- Pairs of local function name and exported name. -/
  exports : List (Name × Name)
  deriving BEq, Repr

/-! ## Lexing and parsing -/

def isOperator (c : Char) : Bool := c == '=' || c == '<' || c == '>' || c == '!' || c == '+'

def isPunct (c : Char) : Bool := ['(', ')', '{', '}', '[', ']', ',', ';', '.', ':'].contains c

def flush (current : List Char) (out : List (List Char)) : List (List Char) :=
  if current.isEmpty then out else current.reverse :: out

/-- Splits on spaces, single punctuation characters and maximal operator runs.
`opRun` records whether `current` holds operator characters. -/
def lexLine : List Char → List Char → Bool → List (List Char) → List (List Char)
  | [], current, _, out => (flush current out).reverse
  | c :: rest, current, opRun, out =>
      if c == ' ' || c == '\t' then lexLine rest [] false (flush current out)
      else if isPunct c then lexLine rest [] false ([c] :: flush current out)
      else if isOperator c then
        if opRun then lexLine rest (c :: current) true out
        else lexLine rest [c] true (flush current out)
      else if opRun then lexLine rest [c] false (flush current out)
      else lexLine rest (c :: current) false out

def digits : List Char → Nat → Option Nat
  | [], n => some n
  | c :: rest, n =>
      if '0' ≤ c ∧ c ≤ '9' then digits rest (n * 10 + (c.toNat - '0'.toNat)) else none

/-- Canonical decimal spelling only: no sign, exponent, separator or leading zero. -/
def decimal (text : List Char) : Option Nat :=
  match text with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | _ => digits text 0

def reserved : List (List Char) :=
  ["break", "case", "const", "continue", "default", "do", "else", "export",
    "for", "function", "if", "import", "in", "instanceof", "let", "new", "null",
    "return", "switch", "this", "throw", "true", "false", "typeof", "undefined",
    "var", "void", "while", "with", "yield", "await", "class", "delete",
    "eval", "arguments"].map String.toList

def identStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
def identRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

/-- A plain local name. Names beginning with `$` are reserved for the module's
own imports, guards, labels and functions, so locals cannot shadow them. -/
def ident (text : List Char) : Option Name :=
  match text with
  | c :: rest =>
      if identStart c && c != '$' && rest.all identRest && !reserved.contains text
      then some text else none
  | [] => none

/-- A `$`-prefixed generated name (labels, functions). -/
def dollarName (text : List Char) : Option Name :=
  match text with
  | '$' :: c :: rest => if identStart c && rest.all identRest then some text else none
  | _ => none

def commaList (parse : List Char → Option α) : List (List Char) → Option (List α)
  | [] => some []
  | [x] => return [← parse x]
  | x :: [','] :: rest => do
      if rest.isEmpty then none else return (← parse x) :: (← commaList parse rest)
  | _ => none

def recordFields : List (List Char) → Option (List (Name × Name))
  | [] => some []
  | [key, [':'], value] => return [(← ident key, ← ident value)]
  | key :: [':'] :: value :: [','] :: rest => do
      if rest.isEmpty then none
      else return (← ident key, ← ident value) :: (← recordFields rest)
  | _ => none

def argument (t : List Char) : Option Expr :=
  match ident t with
  | some n => some (.var n)
  | none => Expr.lit <$> decimal t

def addCall (args : List (List Char)) : Option Expr :=
  if args.getLast? != some [')'] then none else do
  return .call .add (← commaList argument args.dropLast)

/-- Operands. Calls take plain local or literal arguments and may be wrapped
in one pair of parentheses. -/
def operand : List (List Char) → Option Expr
  | [x] => argument x
  | [a, ['.'], ['l', 'e', 'n', 'g', 't', 'h']] => Expr.length <$> ident a
  | [a, ['['], i, [']']] => do return .index (← ident a) (← argument i)
  | ['$', 'a', 'd', 'd'] :: ['('] :: args => addCall args
  | ['('] :: ['$', 'a', 'd', 'd'] :: ['('] :: args =>
      if args.getLast? != some [')'] then none else addCall args.dropLast
  | _ => none

def expression (ts : List (List Char)) : Option Expr :=
  match ts with
  | ['{'] :: rest =>
      if rest.getLast? != some ['}'] then none else Expr.record <$> recordFields rest.dropLast
  | _ =>
    match ts.splitOn ['<'] with
    | [l, r] => do return .lt (← operand l) (← operand r)
    | _ => match ts.splitOn ['=', '=', '='] with
      | [l, r] => do return .strictEq (← operand l) (← operand r)
      | _ => operand ts

/-- One complete statement line ending in a semicolon. -/
def simple : List (List Char) → Option Stmt
  | ['$', 'b', 'y', 't', 'e', 's'] :: ['('] :: v :: [[')'], [';']] => Stmt.checkBytes <$> ident v
  | ['$', 'u', '3', '2'] :: ['('] :: v :: [[')'], [';']] => Stmt.checkU32 <$> ident v
  | [['b', 'r', 'e', 'a', 'k'], [';']] => some .brk
  | [['c', 'o', 'n', 't', 'i', 'n', 'u', 'e'], [';']] => some (.cont none)
  | [['c', 'o', 'n', 't', 'i', 'n', 'u', 'e'], l, [';']] => (Stmt.cont ∘ some) <$> dollarName l
  | ['r', 'e', 't', 'u', 'r', 'n'] :: rest =>
      if rest.getLast? != some [';'] then none else Stmt.ret <$> expression rest.dropLast
  | ['l', 'e', 't'] :: rest =>
      if rest.getLast? != some [';'] then none else Stmt.declare <$> commaList ident rest.dropLast
  | [v, ['+', '='], n, [';']] => do return .addAssign (← ident v) (← decimal n)
  | v :: ['='] :: rest =>
      if rest.getLast? != some [';'] then none else do
      return .assign (← ident v) (← expression rest.dropLast)
  | _ => none

abbrev Lines := List (List (List Char))

def closes (line : List (List Char)) : Bool :=
  line == [['}']] || line == [['}'], ['e', 'l', 's', 'e'], ['{']]

def caseHead : List (List Char) → Option (Option Nat)
  | [['c', 'a', 's', 'e'], n, [':'], ['{']] => (some ·) <$> decimal n
  | [['d', 'e', 'f', 'a', 'u', 'l', 't'], [':'], ['{']] => some none
  | _ => none

/- Each recursive parser consumes fuel and returns the entire unconsumed suffix.
No unknown statement, suffix or top-level effect is skipped. -/
mutual
def parseBlock : Nat → Lines → Option (List Stmt × Lines)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest => do
      if closes line then return ([], line :: rest) else
      let (statement, rest) ← parseStmt fuel line rest
      let (tail, rest) ← parseBlock fuel rest
      return (statement :: tail, rest)

def parseStmt : Nat → List (List Char) → Lines → Option (Stmt × Lines)
  | 0, _, _ => none
  | fuel + 1, line, rest =>
      match line with
      | ['i', 'f'] :: ['('] :: cond =>
          if cond.drop (cond.length - 2) != [[')'], ['{']] then none else do
          let c ← expression (cond.take (cond.length - 2))
          let (yes, middle) ← parseBlock fuel rest
          match middle with
          | [['}']] :: ending => return (.branch c yes [], ending)
          | [['}'], ['e', 'l', 's', 'e'], ['{']] :: middle =>
              let (no, ending) ← parseBlock fuel middle
              let [['}']] :: ending := ending | none
              return (.branch c yes no, ending)
          | _ => none
      | ['s', 'w', 'i', 't', 'c', 'h'] :: ['('] :: subject =>
          if subject.drop (subject.length - 2) != [[')'], ['{']] then none else do
          let e ← expression (subject.take (subject.length - 2))
          let (clauses, ending) ← parseClauses fuel rest
          return (.switch e clauses, ending)
      | l :: [':'] :: ['w', 'h', 'i', 'l', 'e'] :: ['('] :: cond => do
          let l ← dollarName l
          if cond.drop (cond.length - 2) != [[')'], ['{']] then none else
          let c ← expression (cond.take (cond.length - 2))
          let (body, ending) ← parseBlock fuel rest
          let [['}']] :: ending := ending | none
          return (.loop (some l) c body, ending)
      | ['w', 'h', 'i', 'l', 'e'] :: ['('] :: cond => do
          if cond.drop (cond.length - 2) != [[')'], ['{']] then none else
          let c ← expression (cond.take (cond.length - 2))
          let (body, ending) ← parseBlock fuel rest
          let [['}']] :: ending := ending | none
          return (.loop none c body, ending)
      | _ => return (← simple line, rest)

/-- Clauses up to and including the switch's closing brace. -/
def parseClauses : Nat → Lines → Option (List (Option Nat × List Stmt) × Lines)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest =>
      if line == [['}']] then return ([], rest) else do
      let label ← caseHead line
      let (body, ending) ← parseBlock fuel rest
      let [['}']] :: ending := ending | none
      let (tail, ending) ← parseClauses fuel ending
      -- At most one default clause.
      if label.isNone && tail.any (·.1.isNone) then none else
      return ((label, body) :: tail, ending)
end

def parseExports : List (List Char) → Option (List (Name × Name))
  | [] => some []
  | [l, ['a', 's'], e] => return [(← dollarName l, ← ident e)]
  | l :: ['a', 's'] :: e :: [','] :: rest => do
      if rest.isEmpty then none else return (← dollarName l, ← ident e) :: (← parseExports rest)
  | _ => none

def parseFunctions : Nat → Lines → Option Module
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest => do
      match line with
      | ['e', 'x', 'p', 'o', 'r', 't'] :: ['{'] :: names =>
          if rest.isEmpty && names.drop (names.length - 2) == [['}'], [';']] then
            return ⟨[], ← parseExports (names.take (names.length - 2))⟩
          else none
      | ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n'] :: callee :: ['('] :: args =>
          if args.drop (args.length - 2) != [[')'], ['{']] then none else
          let params ← commaList ident (args.take (args.length - 2))
          let (body, rest) ← parseBlock (fuel + 1) rest
          let [['}']] :: rest := rest | none
          let tail ← parseFunctions fuel rest
          return { tail with functions := ⟨← dollarName callee, params, body⟩ :: tail.functions }
      | _ => none

/-- `preamble` is the exact, byte-checked text before the first compiled
function: the import and the input guards. -/
def parseChars (preamble : List Char) (chars : List Char) : Option Module := do
  if chars.take preamble.length != preamble then none else
  let lines := (List.splitOn '\n' (chars.drop preamble.length)).map
    (fun line => lexLine line [] false []) |>.filter (! ·.isEmpty)
  parseFunctions (lines.length + 1) lines

/-! ## Values and evaluation -/

namespace ExceptSimp
@[simp] theorem ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = .error e := rfl
@[simp] theorem map_ok (a : α) (f : α → β) : (f <$> (Except.ok a : Except ε α)) = .ok (f a) := rfl
@[simp] theorem map_error (e : ε) (f : α → β) :
    (f <$> (Except.error e : Except ε α)) = .error e := rfl
@[simp] theorem pure_ok (a : α) : (pure a : Except ε α) = .ok a := rfl
end ExceptSimp

/-- JavaScript values in this subset. `bytes` is a genuine `Uint8Array` whose
contents and length are stable during the call. -/
inductive Value where
  | num (n : Nat)
  | bool (b : Bool)
  | bytes (contents : List Nat)
  | undef
  | record (fields : List (Name × Value))

/-- Exceptions are `thrown` (a JavaScript exception, such as a checked-add
panic or a guard rejection); `stuck` means the program left the modeled
subset; `fuel` means the evaluation bound ran out. -/
inductive Fault where
  | thrown
  | stuck
  | fuel
  deriving DecidableEq, Repr

def u32Max : Nat := 4294967295
def safeLimit : Nat := 9007199254740992

abbrev Locals := List (Name × Value)

def lookup : Locals → Name → Except Fault Value
  | [], _ => .error .stuck
  | (k, v) :: rest, n => if k == n then .ok v else lookup rest n

/-- Assignment updates a declared local in place. -/
def store : Locals → Name → Value → Except Fault Locals
  | [], _, _ => .error .stuck
  | (k, v) :: rest, n, w =>
      if k == n then .ok ((k, w) :: rest) else do return (k, v) :: (← store rest n w)

def declared (ls : Locals) (n : Name) : Bool := ls.any (·.1 == n)

def declare (ls : Locals) : List Name → Except Fault Locals
  | [] => .ok ls
  | n :: rest => if declared ls n then .error .stuck else declare (ls ++ [(n, .undef)]) rest

def primitive : Prim → List Value → Except Fault Value
  | .add, [.num x, .num y] =>
      if x ≤ u32Max ∧ y ≤ u32Max then
        if x + y ≤ u32Max then .ok (.num (x + y)) else .error .thrown
      else .error .stuck
  | _, _ => .error .stuck

def evalExpr (ls : Locals) : Expr → Except Fault Value
  | .var n => lookup ls n
  | .lit n => .ok (.num n)
  | .length a => do
      let .bytes b ← lookup ls a | .error .stuck
      return .num b.length
  | .index a i => do
      let .bytes b ← lookup ls a | .error .stuck
      let .num i ← evalExpr ls i | .error .stuck
      return match b[i]? with
        | some x => .num x
        | none => .undef
  | .lt l r => do
      let .num x ← evalExpr ls l | .error .stuck
      let .num y ← evalExpr ls r | .error .stuck
      return .bool (decide (x < y))
  | .strictEq l r => do
      let .num x ← evalExpr ls l | .error .stuck
      let .num y ← evalExpr ls r | .error .stuck
      return .bool (x == y)
  | .call p args => do
      let vs ← args.attach.mapM (fun ⟨a, _⟩ => evalExpr ls a)
      primitive p vs
  | .record fields => do
      return .record (← fields.mapM (fun (k, v) => do return (k, ← lookup ls v)))

inductive Flow where
  | next
  | brk
  | cont (label : Option Name)
  | ret (value : Value)

/-- The clause bodies executed after a match, with JavaScript fall-through. -/
def switchFrom (clauses : List (Option Nat × List Stmt)) (subject : Nat) : List Stmt :=
  match clauses.findIdx? (·.1 == some subject) with
  | some i => (clauses.drop i).flatMap (·.2)
  | none => match clauses.findIdx? (·.1 == none) with
    | some i => (clauses.drop i).flatMap (·.2)
    | none => []

def matchesLabel (label : Option Name) : Option Name → Bool
  | none => true
  | some l => label == some l

/-- One statement. `run` executes nested statement lists with the remaining
fuel; a loop re-enters itself through `run [statement]`. -/
def stmtStep (run : List Stmt → Locals → Except Fault (Flow × Locals))
    (statement : Stmt) (ls : Locals) : Except Fault (Flow × Locals) :=
  match statement with
  | .declare names => do return (.next, ← declare ls names)
  | .checkBytes n => do
      match ← lookup ls n with
      | .bytes b => if b.length ≤ u32Max then pure (.next, ls) else .error .thrown
      | _ => .error .thrown
  | .checkU32 n => do
      match ← lookup ls n with
      | .num x => if x ≤ u32Max then pure (.next, ls) else .error .thrown
      | _ => .error .thrown
  | .assign n e => do return (.next, ← store ls n (← evalExpr ls e))
  | .addAssign n k => do
      let .num x ← lookup ls n | .error .stuck
      if x + k < safeLimit then return (.next, ← store ls n (.num (x + k)))
      else .error .stuck
  | .loop label c body => do
      let .bool b ← evalExpr ls c | .error .stuck
      if b then do
        let (flow, ls) ← run body ls
        match flow with
        | .next => run [statement] ls
        | .cont l => if matchesLabel label l then run [statement] ls else pure (.cont l, ls)
        | .brk => pure (.next, ls)
        | .ret v => pure (.ret v, ls)
      else pure (.next, ls)
  | .branch c yes no => do
      let .bool b ← evalExpr ls c | .error .stuck
      run (if b then yes else no) ls
  | .switch e clauses => do
      let .num x ← evalExpr ls e | .error .stuck
      let (flow, ls) ← run (switchFrom clauses x) ls
      match flow with
      | .brk => pure (.next, ls)
      | other => pure (other, ls)
  | .brk => pure (.brk, ls)
  | .cont l => pure (.cont l, ls)
  | .ret e => do return (.ret (← evalExpr ls e), ls)

/-- Continue with the rest of a block only after normal completion. -/
def andThen (run : List Stmt → Locals → Except Fault (Flow × Locals)) (rest : List Stmt) :
    Flow × Locals → Except Fault (Flow × Locals)
  | (.next, ls) => run rest ls
  | (other, ls) => .ok (other, ls)

def exec : Nat → List Stmt → Locals → Except Fault (Flow × Locals)
  | 0, _, _ => .error .fuel
  | _ + 1, [], ls => .ok (.next, ls)
  | fuel + 1, statement :: rest, ls =>
      stmtStep (exec fuel) statement ls >>= andThen (exec fuel) rest

theorem exec_cons (k : Nat) (st : Stmt) (rest : List Stmt) (ls : Locals) :
    exec (k + 1) (st :: rest) ls = stmtStep (exec k) st ls >>= andThen (exec k) rest := rfl

/-- Running a statement on its own and then the rest of its block. -/
theorem exec_split (k : Nat) (st : Stmt) (rest : List Stmt) (ls : Locals) :
    exec (k + 2) (st :: rest) ls = exec (k + 2) [st] ls >>= andThen (exec (k + 1)) rest := by
  simp only [exec_cons]
  cases stmtStep (exec (k + 1)) st ls with
  | error e => rfl
  | ok r =>
    obtain ⟨flow, ls⟩ := r
    cases flow <;> rfl

/-- Calls an exported function with fresh locals. A function must return. -/
def call (fuel : Nat) (m : Module) (exported : Name) (args : List Value) : Except Fault Value := do
  let some (local_, _) := m.exports.find? (·.2 == exported) | .error .stuck
  let some f := m.functions.find? (·.name == local_) | .error .stuck
  if f.params.length != args.length then .error .stuck else
  -- Duplicate parameters are a syntax error in strict code.
  let _ ← declare [] f.params
  let ls := f.params.zip args
  let (.ret v, _) ← exec fuel f.body ls | .error .stuck
  pure v

end JsLoops
