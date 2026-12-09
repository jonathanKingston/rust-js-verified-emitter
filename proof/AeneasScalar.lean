import Aeneas
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std
inductive Scalar where
  | u32 | bool | unit
  deriving Repr
inductive Value where
  | unit (value : Unit)
  | uint (value : U32)
  | boolean (value : Bool)
inductive ScalarExpr where
  | unit
  | param (index : Nat)
  | local (index : Nat)
  | literal (value : Fin 4294967296)
  | boolean (value : Bool)
  | equal (left right : ScalarExpr)
  | different (left right : ScalarExpr)
  | less (left right : ScalarExpr)
  | greater (left right : ScalarExpr)
  | not (value : ScalarExpr)
  deriving Repr
inductive Condition where
  | atom (value : ScalarExpr)
  | less (left right : ScalarExpr)
  | greater (left right : ScalarExpr)
  deriving Repr
inductive Tree where
  | ret (value : ScalarExpr)
  | add (left right : ScalarExpr)
  | sub (left right : ScalarExpr)
  | branch (condition : Condition) (yes no : Tree)
  | bind (ty : Scalar) (value body : Tree)
  | panic
  | assertFail
  | call (callee : String) (arguments : List ScalarExpr)
  deriving Repr

def equalValues : Value → Value → Option Bool
  | .unit _, .unit _ => some true
  | .uint x, .uint y => some (x == y)
  | .boolean x, .boolean y => some (x == y)
  | _, _ => none

def evalExpr (params locals : List Value) : ScalarExpr → Option Value
  | .unit => some (.unit ())
  | .param i => params[i]?
  | .local i => locals[i]?
  | .literal v => some (.uint (U32.ofNatCore v.val v.isLt))
  | .boolean b => some (.boolean b)
  | .equal a b => do return .boolean (← equalValues (← evalExpr params locals a) (← evalExpr params locals b))
  | .different a b => do return .boolean (!(← equalValues (← evalExpr params locals a) (← evalExpr params locals b)))
  | .less a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x < y))) | _, _ => none
  | .greater a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (.boolean (decide (x > y))) | _, _ => none
  | .not a => match evalExpr params locals a with | some (.boolean b) => some (.boolean (!b)) | _ => none

def evalCondition (params locals : List Value) : Condition → Option Bool
  | .atom a => match evalExpr params locals a with | some (.boolean b) => some b | _ => none
  | .less a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (decide (x < y)) | _, _ => none
  | .greater a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => some (decide (x > y)) | _, _ => none

def evalWith (params locals : List Value) : Tree → Result Value
  | .ret a => match evalExpr params locals a with | some v => .ok v | none => .fail .undef
  | .add a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x + y) | _, _ => .fail .undef
  | .sub a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x - y) | _, _ => .fail .undef
  | .branch c yes no => match evalCondition params locals c with
      | some b => if b then evalWith params locals yes else evalWith params locals no
      | none => .fail .undef
  | .bind _ value body => do
      let value ← evalWith params locals value
      evalWith params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
  | .call _ _ => .fail .undef

def eval (tree : Tree) (params : List Value) : Result Value := evalWith params [] tree

def encodeExpr : ScalarExpr → String
  | .unit => "[\"unit\"]"
  | .param i => "[\"param\"," ++ toString i ++ "]"
  | .local i => "[\"local\"," ++ toString i ++ "]"
  | .literal v => "[\"literal\"," ++ toString v.val ++ "]"
  | .boolean b => "[\"boolean\"," ++ (if b then "true" else "false") ++ "]"
  | .equal a b => "[\"equal\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .different a b => "[\"different\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .less a b => "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .not a => "[\"not\"," ++ encodeExpr a ++ "]"
def encodeCondition : Condition → String
  | .atom a => encodeExpr a
  | .less a b => "[\"less\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
def encodeScalar : Scalar → String | .unit => "\"unit\"" | .u32 => "\"u32\"" | .bool => "\"bool\""
def encode : Tree → String
  | .ret a => "[\"ret\"," ++ encodeExpr a ++ "]"
  | .add a b => "[\"add\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .sub a b => "[\"sub\"," ++ encodeExpr a ++ "," ++ encodeExpr b ++ "]"
  | .branch c y n => "[\"branch\"," ++ encodeCondition c ++ "," ++ encode y ++ "," ++ encode n ++ "]"
  | .bind ty value body => "[\"bind\"," ++ encodeScalar ty ++ "," ++ encode value ++ "," ++ encode body ++ "]"
  | .panic => "[\"panic\"]"
  | .assertFail => "[\"assert_fail\"]"
  | .call callee arguments => "[\"call\",\"" ++ callee ++ "\",[" ++ String.intercalate "," (arguments.map encodeExpr) ++ "]]"
def document (declName : String) (params : List Scalar) (result : Scalar) (body : Tree) : String :=
  "{\"version\":1,\"functions\":[{\"name\":\"" ++ declName ++ "\",\"parameters\":[" ++
  String.intercalate "," (params.map encodeScalar) ++ "],\"result\":" ++ encodeScalar result ++ ",\"body\":" ++ encode body ++ "}]}"

-- General sequencing/branch facts. These are evaluator facts, not Rust/JS bridges.
theorem return_param (env : List Value) (i : Nat) (v : Value) (h : env[i]? = some v) :
    eval (.ret (.param i)) env = .ok v := by simp [eval, evalWith, evalExpr, h]
theorem select_true (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env [] c = some true) : eval (.branch c y n) env = eval y env := by simp [eval, evalWith, h]
theorem select_false (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env [] c = some false) : eval (.branch c y n) env = eval n env := by simp [eval, evalWith, h]
theorem bind_evaluates_once (env locals : List Value) (ty : Scalar) (value body : Tree) :
    evalWith env locals (.bind ty value body) =
      (do let v ← evalWith env locals value; evalWith env (locals ++ [v]) body) := rfl
theorem unused_panic_is_preserved (env locals : List Value) (ty : Scalar) (body : Tree) :
    evalWith env locals (.bind ty .panic body) = .fail .panic := by simp [evalWith, bind_tc_eq]
@[simp] theorem bind_ite {α β : Type} (p : Prop) [Decidable p] (y n : Result α) (f : α → Result β) :
    Aeneas.Std.bind (if p then y else n) f =
      if p then Aeneas.Std.bind y f else Aeneas.Std.bind n f := by by_cases p <;> simp_all
-- Nondependent elimination of the scalar wrapper, used only by source certificates.
@[simp] theorem u32_cases {α : Sort u} (value : U32) (f : BitVec 32 → α) :
    @UScalar.casesOn .U32 (fun _ => α) value f = f value.bv := by cases value; rfl

theorem dispatch_uint (params locals : List Value) (s tag : ScalarExpr)
    (x y : U32) (yes no : Tree)
    (hs : evalExpr params locals s = some (.uint x))
    (ht : evalExpr params locals tag = some (.uint y)) :
    evalWith params locals (.branch (.atom (.equal s tag)) yes no) =
      if x = y then evalWith params locals yes else evalWith params locals no := by
  simp [evalWith, evalCondition, evalExpr, equalValues, hs, ht, Bool.beq_eq_decide_eq]
theorem return_unit (params locals : List Value) :
    evalWith params locals (.ret .unit) = .ok (.unit ()) := rfl
theorem unit_bind_preserves_failure (params locals : List Value) (body : Tree) :
    evalWith params locals (.bind .unit .assertFail body) = .fail .assertionFailure := by
  simp [evalWith, bind_tc_eq]
theorem unit_equality (x y : Unit) : equalValues (.unit x) (.unit y) = some true := rfl
end AeneasScalar
#print axioms AeneasScalar.return_param
#print axioms AeneasScalar.select_true
#print axioms AeneasScalar.select_false
#print axioms AeneasScalar.bind_evaluates_once
#print axioms AeneasScalar.unused_panic_is_preserved
#print axioms AeneasScalar.bind_ite

#print axioms AeneasScalar.u32_cases
#print axioms AeneasScalar.dispatch_uint

#print axioms AeneasScalar.return_unit
#print axioms AeneasScalar.unit_bind_preserves_failure
#print axioms AeneasScalar.unit_equality
