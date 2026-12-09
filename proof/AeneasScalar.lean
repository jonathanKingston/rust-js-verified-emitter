import Aeneas
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std
inductive Scalar where
  | u32 | bool
  deriving Repr
inductive Value where
  | uint (value : U32)
  | boolean (value : Bool)
inductive Atom where
  | param (index : Nat)
  | literal (value : Fin 4294967296)
  | boolean (value : Bool)
  deriving Repr
inductive Condition where
  | atom (value : Atom)
  | less (left right : Atom)
  | greater (left right : Atom)
  deriving Repr
inductive Tree where
  | ret (value : Atom)
  | add (left right : Atom)
  | sub (left right : Atom)
  | branch (condition : Condition) (yes no : Tree)
  deriving Repr

def evalAtom (env : List Value) : Atom → Option Value
  | .param i => env[i]?
  | .literal v => some (.uint (U32.ofNatCore v.val v.isLt))
  | .boolean b => some (.boolean b)
def evalCondition (env : List Value) : Condition → Option Bool
  | .atom a => match evalAtom env a with | some (.boolean b) => some b | _ => none
  | .less a b => match evalAtom env a, evalAtom env b with
      | some (.uint x), some (.uint y) => some (decide (x < y)) | _, _ => none
  | .greater a b => match evalAtom env a, evalAtom env b with
      | some (.uint x), some (.uint y) => some (decide (x > y)) | _, _ => none
def eval (tree : Tree) (env : List Value) : Result Value :=
  match tree with
  | .ret a => match evalAtom env a with | some v => .ok v | none => .fail .undef
  | .add a b => match evalAtom env a, evalAtom env b with
      | some (.uint x), some (.uint y) => do return .uint (← x + y) | _, _ => .fail .undef
  | .sub a b => match evalAtom env a, evalAtom env b with
      | some (.uint x), some (.uint y) => do return .uint (← x - y) | _, _ => .fail .undef
  | .branch c yes no => match evalCondition env c with
      | some true => eval yes env | some false => eval no env | none => .fail .undef

def encodeAtom : Atom → String
  | .param i => "[\"param\"," ++ toString i ++ "]"
  | .literal v => "[\"literal\"," ++ toString v.val ++ "]"
  | .boolean b => "[\"boolean\"," ++ (if b then "true" else "false") ++ "]"
def encodeCondition : Condition → String
  | .atom a => encodeAtom a
  | .less a b => "[\"less\"," ++ encodeAtom a ++ "," ++ encodeAtom b ++ "]"
  | .greater a b => "[\"greater\"," ++ encodeAtom a ++ "," ++ encodeAtom b ++ "]"
def encode : Tree → String
  | .ret a => "[\"ret\"," ++ encodeAtom a ++ "]"
  | .add a b => "[\"add\"," ++ encodeAtom a ++ "," ++ encodeAtom b ++ "]"
  | .sub a b => "[\"sub\"," ++ encodeAtom a ++ "," ++ encodeAtom b ++ "]"
  | .branch c y n => "[\"branch\"," ++ encodeCondition c ++ "," ++ encode y ++ "," ++ encode n ++ "]"
def encodeScalar : Scalar → String | .u32 => "\"u32\"" | .bool => "\"bool\""
def document (declName : String) (params : List Scalar) (result : Scalar) (body : Tree) : String :=
  "{\"version\":1,\"functions\":[{\"name\":\"" ++ declName ++ "\",\"parameters\":[" ++
  String.intercalate "," (params.map encodeScalar) ++ "],\"result\":" ++ encodeScalar result ++ ",\"body\":" ++ encode body ++ "}]}"

-- Small general evaluator facts, not a Rust lowering or native-JS proof.
theorem return_param (env : List Value) (i : Nat) (v : Value) (h : env[i]? = some v) :
    eval (.ret (.param i)) env = .ok v := by simp [eval, evalAtom, h]
theorem select_true (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env c = some true) : eval (.branch c y n) env = eval y env := by simp [eval, h]
theorem select_false (env : List Value) (c : Condition) (y n : Tree)
    (h : evalCondition env c = some false) : eval (.branch c y n) env = eval n env := by simp [eval, h]
end AeneasScalar
#print axioms AeneasScalar.return_param
#print axioms AeneasScalar.select_true
#print axioms AeneasScalar.select_false
