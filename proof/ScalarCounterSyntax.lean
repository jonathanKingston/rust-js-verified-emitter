import CounterValidation
set_option Aeneas.customDoElab false
namespace ScalarCounterSyntax
open Aeneas Aeneas.Std CounterValidation
structure Profile where
  preamble : List Char
  symbols : List (List Char × Nat)
  legacyNames : Bool := true
  addName : List Char := "$s0_checkedAddU32".toList
  subName : List Char := "$s4_checkedSubU32".toList
  u32Name : List Char := "$u32".toList
  boolName : List Char := "$bool".toList
def symbolId (profile : Profile) (text : List Char) : Option Nat := do
  let [stem, _] := List.splitOn '_' text | none
  let index ← named ['$', 's'] stem
  let entry ← profile.symbols[index]?
  if entry.1 == text then some entry.2 else none

def varId (profile : Profile) (text : List Char) : Option Nat :=
  if profile.legacyNames then ((CounterValidation.varId text).filter (· < 100)).orElse (fun _ => (symbolId profile) text)
  else symbolId profile text
def functionId (profile : Profile) (text : List Char) : Option Nat :=
  if profile.legacyNames then ((CounterValidation.functionId text).filter (· < 1000)).orElse (fun _ => (symbolId profile) text)
  else symbolId profile text
def atom (profile : Profile) (text : List Char) : Option Atom :=
  if text == ['u','n','d','e','f','i','n','e','d'] then some .undef
  else (Atom.local <$> (varId profile) text).orElse (fun _ => Atom.lit <$> decimal text)
def expression (profile : Profile) : List (List Char) → Option Expr
  | [x] => Expr.atom <$> (atom profile) x
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Expr.field <$> (varId profile) v
  | [['{'], ['c', 'o', 'u', 'n', 't'], [':'], x, ['}']] => Expr.record <$> (atom profile) x
  | _ => none

def place (profile : Profile) : List (List Char) → Option Place
  | [v] => Place.local <$> (varId profile) v
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Place.field <$> (varId profile) v
  | _ => none

def target (profile : Profile) (text : List Char) : Option Target :=
  if text == profile.addName then some .add
  else if text == profile.subName then some .sub
  else Target.fn <$> (functionId profile) text

def assignment (profile : Profile) (lhs rhs : List (List Char)) : Option Stmt := do
  let dest ← (place profile) lhs
  match rhs with
  | callee :: ['('] :: args =>
      let .local id := dest | none
      if args.getLast? != some [')'] then none
      else return .call id (← (target profile) callee) (← commaList (atom profile) args.dropLast)
  | [left, ['<'], right] => do
      let .local id := dest | none
      return .call id .lt [← (atom profile) left, ← (atom profile) right]
  | [left, ['>'], right] => do
      let .local id := dest | none
      return .call id .gt [← (atom profile) left, ← (atom profile) right]
  | _ => return .assign dest (← (expression profile) rhs)

def simple (profile : Profile) (tokens : List (List Char)) : Option (List Stmt) := do
  match tokens with
  | ['r','e','t','u','r','n'] :: callee :: ['('] :: args =>
      if args.drop (args.length - 2) != [[')'], [';']] then none else
      return [.call 999 (← (target profile) callee) (← commaList (atom profile) (args.take (args.length - 2))), .ret (.local 999)]
  | ['c','o','n','s','t'] :: rest =>
      if rest.getLast? != some [';'] then none else
      match List.splitOn ['='] rest.dropLast with
      | [lhs, rhs] => return [← (assignment profile) lhs rhs]
      | _ => none
  | callee :: ['('] :: v :: [[')'], [';']] =>
      if callee == profile.u32Name then return [.checkU32 (← (varId profile) v)]
      else if callee == profile.boolName then return [.checkBool (← (varId profile) v)]
      else none
  | [['r','e','t','u','r','n'], value, [';']] => return [.ret (← (atom profile) value)]
  | ['l','e','t'] :: rest =>
      if rest.getLast? != some [';'] then none else return [.declare (← commaList (varId profile) rest.dropLast)]
  | ts =>
      if ts.getLast? != some [';'] then none else
      match List.splitOn ['='] ts.dropLast with
      | [lhs, rhs] => return [← (assignment profile) lhs rhs]
      | _ => none

/- Each recursive parser consumes fuel and returns the entire unconsumed suffix.
No unknown statement, suffix, duplicate module or top-level effect is skipped. -/
def parseBlock (profile : Profile) : Nat → List (List (List Char)) → Option (List Stmt × List (List (List Char)))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest => do
      if line == [['}']] || line == [['}'], ['e', 'l', 's', 'e'], ['{']] then
        return ([], line :: rest)
      else
        let (statement, rest) ← match line with
          | [['i', 'f'], ['('], cond, [')'], ['{']] => do
              let (yes, middle) ← (parseBlock profile) fuel rest
              let [['}'], ['e', 'l', 's', 'e'], ['{']] :: middle := middle | none
              let (no, ending) ← (parseBlock profile) fuel middle
              let [['}']] :: ending := ending | none
              pure ([Stmt.branch (← (varId profile) cond) yes no], ending)
          | _ => pure (← (simple profile) line, rest)
        let (tail, rest) ← (parseBlock profile) fuel rest
        return (statement ++ tail, rest)

def parseFunctions (profile : Profile) : Nat → List (List (List Char)) → Option Module
  | 0, _ => none
  | fuel + 1, line :: rest => do
      match line with
      | [['e','x','p','o','r','t'], ['{'], free, ['a','s'], ['u','p','d','a','t','e'], ['}'], [';']] =>
          let [[['e','x','p','o','r','t'], ['{'], mutable, ['a','s'], ['u','p','d','a','t','e','_','m','u','t'], ['}'], [';']]] := rest | none
          return ⟨[], ← (functionId profile) free, ← (functionId profile) mutable⟩
      | [['e', 'x', 'p', 'o', 'r', 't'], ['{'], free, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e'], [','], mutable, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e', '_', 'm', 'u', 't'], ['}'], [';']] =>
          if rest.isEmpty then return ⟨[], ← (functionId profile) free, ← (functionId profile) mutable⟩ else none
      | ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n'] :: callee :: ['('] :: args =>
          if args.drop (args.length - 2) != [[')'], ['{']] then none else
          let params ← commaList (varId profile) (args.take (args.length - 2))
          let (body, rest) ← (parseBlock profile) (fuel + 1) rest
          let [['}']] :: rest := rest | none
          let tail ← (parseFunctions profile) fuel rest
          return { tail with functions := ⟨← (functionId profile) callee, params, body⟩ :: tail.functions }
      | _ => none
  | _ + 1, [] => none

def parseChars (profile : Profile) (chars : List Char) : Option Module := do
  let header := profile.preamble
  if chars.take header.length != header then none else
  let lines := (List.splitOn '\n' (chars.drop header.length)).map
    (fun line => lexLine line [] []) |>.filter (! ·.isEmpty)
  (parseFunctions profile) (lines.length + 1) lines

def parseModule (profile : Profile) (text : String) : Option Module := (parseChars profile) text.toList


end ScalarCounterSyntax
