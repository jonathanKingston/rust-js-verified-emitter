/- A verified expression emitter for the checked-u32 part of the JavaScript target. -/

namespace ScalarEmitter

def limit : Nat := 4294967296

inductive Input where
  | x | y
  deriving DecidableEq, Repr

def Environment := Input → Nat

inductive Source where
  | input (name : Input)
  | zero | one
  | add (left right : Source)
  | sub (left right : Source)
  | ifLt (left right whenTrue whenFalse : Source)
  deriving Repr

/- The target expressions are calls to the two fixed JS runtime helpers,
   numeric leaves, or a JavaScript conditional expression. -/
inductive Js where
  | input (name : Input)
  | zero | one
  | callAdd (left right : Js)
  | callSub (left right : Js)
  | conditionalLt (left right whenTrue whenFalse : Js)
  deriving DecidableEq, Repr

def lower : Source → Js
  | .input name => .input name
  | .zero => .zero
  | .one => .one
  | .add left right => .callAdd (lower left) (lower right)
  | .sub left right => .callSub (lower left) (lower right)
  | .ifLt left right whenTrue whenFalse =>
      .conditionalLt (lower left) (lower right) (lower whenTrue) (lower whenFalse)

def sourceAdd (left right : Nat) : Option Nat :=
  if left + right < limit then some (left + right) else none

def sourceSub (left right : Nat) : Option Nat :=
  if right ≤ left then some (left - right) else none

def hostAdd (left right : Nat) : Option Nat :=
  if left + right > limit - 1 then none else some (left + right)

def hostSub (left right : Nat) : Option Nat :=
  if left < right then none else some (left - right)

theorem add_agrees (left right : Nat) : hostAdd left right = sourceAdd left right := by
  unfold hostAdd sourceAdd limit
  split <;> split <;> first | rfl | (exfalso; omega)

theorem byte_loop_increment (offset length : Nat)
    (inBounds : offset < length) (boundedLength : length < limit) :
    sourceAdd offset 1 = some (offset + 1) := by
  have fits : offset + 1 < limit := by omega
  simp [sourceAdd, fits]

theorem sub_agrees (left right : Nat) : hostSub left right = sourceSub left right := by
  unfold hostSub sourceSub
  split <;> split <;> first | rfl | (exfalso; omega)

def evalSource (env : Environment) : Source → Option Nat
  | .input name => some (env name)
  | .zero => some 0
  | .one => some 1
  | .add left right => do
      let x ← evalSource env left
      let y ← evalSource env right
      sourceAdd x y
  | .sub left right => do
      let x ← evalSource env left
      let y ← evalSource env right
      sourceSub x y
  | .ifLt left right whenTrue whenFalse => do
      let x ← evalSource env left
      let y ← evalSource env right
      if x < y then evalSource env whenTrue else evalSource env whenFalse

def evalJs (env : Environment) : Js → Option Nat
  | .input name => some (env name)
  | .zero => some 0
  | .one => some 1
  | .callAdd left right => do
      let x ← evalJs env left
      let y ← evalJs env right
      hostAdd x y
  | .callSub left right => do
      let x ← evalJs env left
      let y ← evalJs env right
      hostSub x y
  | .conditionalLt left right whenTrue whenFalse => do
      let x ← evalJs env left
      let y ← evalJs env right
      if x < y then evalJs env whenTrue else evalJs env whenFalse

theorem boolean_comparison_agrees (env : Environment) (left right : Input) :
    (evalJs env (.conditionalLt (.input left) (.input right) .one .zero)).map (· == 1) =
      some (decide (env left < env right)) := by
  by_cases h : env left < env right <;> simp [evalJs, h]

theorem lower_correct (env : Environment) (expr : Source) :
    evalJs env (lower expr) = evalSource env expr := by
  induction expr <;> simp_all [lower, evalJs, evalSource, add_agrees, sub_agrees]

def Js.size : Js → Nat
  | .input _ | .zero | .one => 1
  | .callAdd left right | .callSub left right => left.size + right.size + 1
  | .conditionalLt left right whenTrue whenFalse =>
      left.size + right.size + whenTrue.size + whenFalse.size + 1

def chars : Js → List Char
  | .input .x => ['x']
  | .input .y => ['y']
  | .zero => ['0']
  | .one => ['1']
  | .callAdd left right => ['a', '('] ++ chars left ++ [','] ++ chars right ++ [')']
  | .callSub left right => ['s', '('] ++ chars left ++ [','] ++ chars right ++ [')']
  | .conditionalLt left right whenTrue whenFalse =>
      ['('] ++ chars left ++ ['<'] ++ chars right ++ ['?'] ++ chars whenTrue ++
      [':'] ++ chars whenFalse ++ [')']

def printJs (expr : Js) : String := String.ofList (chars expr)

def takeChar (expected : Char) : List Char → Option (List Char)
  | actual :: rest => if expected == actual then some rest else none
  | [] => none

def parse : Nat → List Char → Option (Js × List Char)
  | 0, _ => none
  | _ + 1, 'x' :: rest => some (.input .x, rest)
  | _ + 1, 'y' :: rest => some (.input .y, rest)
  | _ + 1, '0' :: rest => some (.zero, rest)
  | _ + 1, '1' :: rest => some (.one, rest)
  | fuel + 1, 'a' :: '(' :: rest => do
      let (left, rest) ← parse fuel rest
      let rest ← takeChar ',' rest
      let (right, rest) ← parse fuel rest
      let rest ← takeChar ')' rest
      return (.callAdd left right, rest)
  | fuel + 1, 's' :: '(' :: rest => do
      let (left, rest) ← parse fuel rest
      let rest ← takeChar ',' rest
      let (right, rest) ← parse fuel rest
      let rest ← takeChar ')' rest
      return (.callSub left right, rest)
  | fuel + 1, '(' :: rest => do
      let (left, rest) ← parse fuel rest
      let rest ← takeChar '<' rest
      let (right, rest) ← parse fuel rest
      let rest ← takeChar '?' rest
      let (whenTrue, rest) ← parse fuel rest
      let rest ← takeChar ':' rest
      let (whenFalse, rest) ← parse fuel rest
      let rest ← takeChar ')' rest
      return (.conditionalLt left right whenTrue whenFalse, rest)
  | _ + 1, _ => none

theorem parse_chars (expr : Js) (fuel : Nat) (rest : List Char) (enough : expr.size < fuel) :
    parse fuel (chars expr ++ rest) = some (expr, rest) := by
  induction expr generalizing fuel rest with
  | input name =>
      cases name <;> cases fuel <;> simp_all [Js.size, chars, parse]
  | zero => cases fuel <;> simp_all [Js.size, chars, parse]
  | one => cases fuel <;> simp_all [Js.size, chars, parse]
  | callAdd left right ihL ihR =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [Js.size] at enough
          have leftFits : left.size < fuel := by omega
          have rightFits : right.size < fuel := by omega
          simp [chars, List.append_assoc, parse, ihL, ihR, leftFits, rightFits, takeChar]
  | callSub left right ihL ihR =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [Js.size] at enough
          have leftFits : left.size < fuel := by omega
          have rightFits : right.size < fuel := by omega
          simp [chars, List.append_assoc, parse, ihL, ihR, leftFits, rightFits, takeChar]
  | conditionalLt left right whenTrue whenFalse ihL ihR ihT ihF =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [Js.size] at enough
          have leftFits : left.size < fuel := by omega
          have rightFits : right.size < fuel := by omega
          have trueFits : whenTrue.size < fuel := by omega
          have falseFits : whenFalse.size < fuel := by omega
          simp [chars, List.append_assoc, parse, ihL, ihR, ihT, ihF,
            leftFits, rightFits, trueFits, falseFits, takeChar]

def parseJs (fuel : Nat) (text : String) : Option Js := do
  let (expr, rest) ← parse fuel text.toList
  if rest.isEmpty then some expr else none

theorem printer_correct (expr : Js) (fuel : Nat) (enough : expr.size < fuel) :
    parseJs fuel (printJs expr) = some expr := by
  have roundtrip := parse_chars expr fuel [] enough
  simp only [List.append_nil] at roundtrip
  simp [parseJs, printJs, roundtrip]

def emit (expr : Source) : String := printJs (lower expr)

theorem emission_correct (env : Environment) (expr : Source) (fuel : Nat)
    (enough : (lower expr).size < fuel) :
    (parseJs fuel (emit expr)).map (evalJs env) = some (evalSource env expr) := by
  rw [emit, printer_correct (lower expr) fuel enough]
  simp [lower_correct]

end ScalarEmitter

#print axioms ScalarEmitter.lower_correct
#print axioms ScalarEmitter.printer_correct
#print axioms ScalarEmitter.emission_correct
