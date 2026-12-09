import AeneasScalarTactics
import Lean
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
private def scalar (e : Expr) : MetaM Scalar := do
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Bool) then return .bool
  throwError "unsupported scalar signature: {e}"
private def atom (arity : Nat) (e : Expr) : MetaM Atom := do
  let e := e.consumeMData
  if let .bvar i := e then
    if i < arity then return .param (arity-1-i) else throwError "out-of-scope parameter"
  if e == mkConst ``Bool.true then return .boolean true
  if e == mkConst ``Bool.false then return .boolean false
  if head e ``Aeneas.Std.U32.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u32 literal"
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 literal out of range"
  throwError "unsupported scalar atom: {e}"
private def condition (arity : Nat) (e : Expr) : MetaM Condition := do
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return .atom (← atom arity a[1]!)
  if head e ``LT.lt 4 then return .less (← atom arity a[2]!) (← atom arity a[3]!)
  if head e ``GT.gt 4 then return .greater (← atom arity a[2]!) (← atom arity a[3]!)
  throwError "unsupported scalar condition: {e}"
private partial def reify (arity fuel : Nat) (e : Expr) : MetaM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``ite 5 then return .branch (← condition arity a[1]!) (← reify arity (fuel-1) a[3]!) (← reify arity (fuel-1) a[4]!)
  if head e ``Aeneas.Std.Result.ok 2 then return .ret (← atom arity a[1]!)
  if head e ``HAdd.hAdd 6 then return .add (← atom arity a[4]!) (← atom arity a[5]!)
  if head e ``HSub.hSub 6 then return .sub (← atom arity a[4]!) (← atom arity a[5]!)
  throwError "unsupported functional operation/effect: {e}"
private def termAtom : Atom → String
  | .param i => s!"(.param {i})"
  | .literal v => s!"(.literal ⟨{v.val}, by decide⟩)"
  | .boolean b => s!"(.boolean {b})"
private def termCondition : Condition → String
  | .atom a => s!"(.atom {termAtom a})"
  | .less a b => s!"(.less {termAtom a} {termAtom b})"
  | .greater a b => s!"(.greater {termAtom a} {termAtom b})"
private def term : Tree → String
  | .ret a => s!"(.ret {termAtom a})"
  | .add a b => s!"(.add {termAtom a} {termAtom b})"
  | .sub a b => s!"(.sub {termAtom a} {termAtom b})"
  | .branch c y n => s!"(.branch {termCondition c} {term y} {term n})"
private def propAtom (names : List String) : Atom → String
  | .param i => "(" ++ names[i]! ++ ".val : Nat)"
  | .literal v => s!"({v.val} : Nat)"
  | .boolean _ => "unsupported_boolean_comparison"
private def propositions (names : List String) : Tree → List String
  | .branch c y n =>
      let own := match c with
        | .less a b => [propAtom names a ++ " < " ++ propAtom names b]
        | .greater a b => [propAtom names b ++ " < " ++ propAtom names a]
        | _ => []
      own ++ propositions names y ++ propositions names n
  | _ => []
private def typeName : Scalar → String | .u32 => "U32" | .bool => "Bool"
private def typeTerm : Scalar → String | .u32 => ".u32" | .bool => ".bool"
private def valueCtor : Scalar → String | .u32 => "Value.uint" | .bool => "Value.boolean"
private partial def declaration (e t : Expr) (params : List Scalar := []) : MetaM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ _ rest .default =>
      if params.length >= 16 then throwError "scalar arity limit exceeded"
      declaration body rest (params ++ [← scalar ty])
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      return (params, ← scalar result.getAppArgs[0]!, ← reify params.length 64 body)
private def validName (s : String) : Bool :=
  s.splitOn "." |>.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !p.toList.head!.isDigit)
def main (args : List String) : IO UInt32 := do
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration name")
  let env ← importModules #[{module := moduleText.toName}] {} 0
  let ((params,result,tree),_,_) ← (do
    let info ← getConstInfo rootText.toName
    let some value := info.value? | throwError "expected definition"
    declaration value info.type : MetaM (List Scalar × Scalar × Tree)).toIO
      {fileName := "functional scalar export",fileMap := default} {env := env}
  let names := params.zipIdx |>.map (fun (_,i) => s!"p{i}")
  let binders := params.zip names |>.map (fun (ty,p) => s!"({p} : {typeName ty})")
  let values := params.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
  let boolCases := params.zip names |>.filterMap (fun (ty,p) => match ty with | .bool => some s!"cases {p} <;> " | _ => none)
  let props := (propositions names tree).eraseDups
  if props.length + boolCases.length > 8 then throw (IO.userError "source-certificate comparison budget exceeded")
  let propCases := props.zipIdx |>.map (fun (p,i) => s!"by_cases h{i} : {p} <;> ")
  let hypotheses := props.zipIdx |>.map (fun (_,i) => s!"h{i}")
  let source := "_root_." ++ rootText ++ " " ++ String.intercalate " " names
  let paramsTerm := "[" ++ String.intercalate "," (params.map typeTerm) ++ "]"
  let simpCode := "scalar_finish [program, eval, evalAtom, evalCondition, _root_." ++ rootText ++ ", pure_tc_eq, bind_tc_eq" ++ (if hypotheses.isEmpty then "" else "," ++ String.intercalate "," hypotheses) ++ "]"
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nset_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasScalarArtifact\n" ++
    "def program : Tree := " ++ term tree ++ "\n" ++
    "theorem source_eq " ++ String.intercalate " " binders ++ " :\n  eval program [" ++ String.intercalate "," values ++ "] =\n" ++
    "    (do return " ++ valueCtor result ++ " (← " ++ source ++ ")) := by\n  " ++ String.join boolCases ++ String.join propCases ++
    simpCode ++ "\n" ++
    "theorem json_matches : document " ++ reprStr rootText ++ " " ++ paramsTerm ++ " " ++ typeTerm result ++
    " program = include_str " ++ reprStr reference ++ " := by rfl\nend AeneasScalarArtifact\n" ++
    "#print axioms AeneasScalarArtifact.source_eq\n"
  IO.FS.writeFile output (document rootText params result tree)
  IO.FS.writeFile certificate cert
  return 0
