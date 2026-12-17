import FloatTargetModel

set_option maxRecDepth 4096

namespace Vetch.Add32Fragment

/-- Independent, deliberately small language for this generated function.
    The evaluator is a model, not the ECMAScript semantics of accepted text. -/
inductive Arg where
  | left | right
  deriving DecidableEq, BEq, Repr

inductive Guard where
  | typeofNumberAndSameAsFround (arg : Arg)
  deriving DecidableEq, BEq, Repr

inductive Expr where
  | param (arg : Arg)
  | numberAdd (a b : Expr)
  | fround (value : Expr)
  deriving DecidableEq, BEq, Repr

structure Module where
  guards : List Guard
  result : Expr
  deriving DecidableEq, BEq, Repr

def guardedAdd : Module :=
  ⟨[.typeofNumberAndSameAsFround .left, .typeofNumberAndSameAsFround .right],
    .fround (.numberAdd (.param .left) (.param .right))⟩

/-- Indentation is insignificant; line boundaries are not, so a newline
    directly after `return` is not normalized away. No other JS is admitted. -/
def splitLines : List Char → List Char → List (List Char)
  | [], rev => [rev.reverse]
  | c :: cs, rev =>
    if c = '\n' then rev.reverse :: splitLines cs []
    else splitLines cs (c :: rev)

def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

def sourceLines (s : String) : List String :=
  let lines := (splitLines s.toList []).map fun line =>
    String.ofList ((line.dropWhile horizontal).reverse.dropWhile horizontal).reverse
  lines.filter (· != "")

def parseGuardCall : String → Option Guard
  | "$guard_f32(v1);" => some (.typeofNumberAndSameAsFround .left)
  | "$guard_f32(v2);" => some (.typeofNumberAndSameAsFround .right)
  | _ => none

def parseSum : String → Option Expr
  | "v0 = Math.fround(v3 + v4);" =>
    some (.fround (.numberAdd (.param .left) (.param .right)))
  | "v0 = v3 + v4;" => some (.numberAdd (.param .left) (.param .right))
  | _ => none

/-- Only the fixed lexical skeleton and exact variable flow of this emitter
    version. Parsing recognizes an unrounded sum as a different AST;
    checking rejects that AST. The helper body is checked independently. -/
def parse (s : String) : Option Module := do
  match sourceLines s with
  | ["// Generated from Charon LLBC.",
      "function $guard_f32(value) {",
      "if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {",
      "throw new TypeError(\"Expected an f32 Number\");", "}", "}",
      "function $f20(v1, v2) {", g1, g2,
      "let v0, v3, v4;", "v3 = v1;", "v4 = v2;", sum, "return v0;", "}",
      "export { $f20 as add32 };"] =>
      return ⟨[← parseGuardCall g1, ← parseGuardCall g2], ← parseSum sum⟩
  | _ => none

def check (s : String) : Option Module := do
  let m ← parse s
  if m = guardedAdd then some m else none

def getArg (a b : Float.Model) : Arg → Float.Model
  | .left => a
  | .right => b

/-- Explicit binary32 rounding, followed by exact-widening candidate.
    Pack then unpack f32 *before* widening to enforce binary32 overflow.
    This does not use the opaque runtime cast operators. -/
def roundNumber (n : Float.Model) : Float.Model :=
  let r32 := Float32.Model.pack
    (Vetch.F32TargetModel.convert Float.Model.Format.binary32 n.unpack)
  Float.Model.pack (Vetch.F32TargetModel.convert Float.Model.Format.binary64 r32.unpack)

def eval (a b : Float.Model) : Expr → Float.Model
  | .param arg => getArg a b arg
  | .numberAdd l r => Float.Model.add (eval a b l) (eval a b r)
  | .fround x => roundNumber (eval a b x)

inductive Input where
  | nonNumber
  | number (n : Float.Model)

def accepts : Input → Bool
  | .nonNumber => false
  | .number n => decide (n = roundNumber n)

def evaluate (m : Module) (a b : Input) : Option Float.Model := do
  let checkArg := fun
    | Guard.typeofNumberAndSameAsFround .left => accepts a
    | Guard.typeofNumberAndSameAsFround .right => accepts b
  if !(m.guards.all checkArg) then none
  else match a, b with
    | .number l, .number r => some (eval l r m.result)
    | _, _ => none

theorem check_ast {s m} (h : check s = some m) : m = guardedAdd := by
  unfold check at h
  cases ph : parse s with
  | none => simp [ph] at h
  | some p =>
    by_cases same : p = guardedAdd
    · simpa [ph, same, eq_comm] using h
    · simp [ph, same] at h

theorem recognized_model {s m} (h : check s = some m) (a b : Float.Model) :
    evaluate m (.number a) (.number b) =
      if a = roundNumber a ∧ b = roundNumber b then
        some (roundNumber (Float.Model.add a b)) else none := by
  rw [check_ast h]
  simp [evaluate, guardedAdd, accepts, eval, getArg]
  by_cases both : a = roundNumber a ∧ b = roundNumber b
  · have no : ¬(¬a = roundNumber a ∨ ¬b = roundNumber b) :=
      fun h => h.elim (fun ha => ha both.1) (fun hb => hb both.2)
    rw [ite_eq_right no, ite_eq_left both]
  · have no : ¬a = roundNumber a ∨ ¬b = roundNumber b := by
      by_cases ha : a = roundNumber a
      · exact Or.inr (fun hb => both ⟨ha, hb⟩)
      · exact Or.inl ha
    rw [ite_eq_left no, ite_eq_right both]

theorem recognized_non_number {s m} (h : check s = some m) (a : Input) :
    evaluate m .nonNumber a = none ∧ evaluate m a .nonNumber = none := by
  rw [check_ast h]
  simp [evaluate, guardedAdd, accepts]

def exact : String := include_str "exact-add32.mjs"

/-- Executable regression controls, not theorem premises. The two generic
    model theorems above are proved by the kernel for arbitrary recognized input. -/
def regression : IO Unit := do
  unless check exact == some guardedAdd do
    throw (IO.userError "exact add32 refused")
  let unrounded := include_str "unrounded.mjs"
  unless (parse unrounded).isSome && (check unrounded).isNone do
    throw (IO.userError "unrounded control did not parse and then fail the AST check")
  for bad in [include_str "wrong-guard.mjs", include_str "duplicate-guard.mjs",
              include_str "asi-return.mjs"] do
    unless (check bad).isNone do
      throw (IO.userError "control unexpectedly accepted")
  IO.println "exact source accepted; unrounded, wrong guard, duplicate guard, and ASI return refused"
#eval regression
#print axioms recognized_model
#print axioms recognized_non_number
end Vetch.Add32Fragment
