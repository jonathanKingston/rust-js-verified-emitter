import AeneasScalarTactics
import Lean
import Lean.Meta.Match.MatcherApp.Basic
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
private def scalar (e : Expr) : MetaM Scalar := do
  if ← isDefEq e (mkConst ``Unit) then return .unit
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Bool) then return .bool
  throwError "unsupported scalar signature: {e}"
private def natLiteral (e : Expr) : MetaM Nat := do
  let e := if head e ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let .lit (.natVal n) := e | throwError "expected natural literal"
  return n
private def patternLiteral (e : Expr) : MetaM ScalarExpr := do
  unless head e ``Aeneas.Std.UScalar.mk 2 && e.getAppArgs[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 do
    throwError "expected u32 literal pattern"
  let bv := e.getAppArgs[1]!
  unless head bv ``BitVec.ofNat 2 do throwError "expected bitvector literal pattern"
  unless (← natLiteral bv.getAppArgs[0]!) == 32 do throwError "expected 32-bit pattern"
  let n ← natLiteral bv.getAppArgs[1]!
  if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 pattern out of range"
mutual
private partial def expression (ctx : List (Option ScalarExpr)) (fuel : Nat) (e : Expr) : MetaM ScalarExpr := do
  if fuel == 0 then throwError "scalar expression depth exceeded"
  let e := e.consumeMData
  if let .bvar i := e then
    let some (some value) := ctx[i]? | throwError "out-of-scope or unsupported scalar value"
    return value
  if e == mkConst ``Unit.unit then return .unit
  if e == mkConst ``Bool.true then return .boolean true
  if e == mkConst ``Bool.false then return .boolean false
  if head e ``Aeneas.Std.U32.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u32 literal"
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 literal out of range"
  let a := e.getAppArgs
  if head e ``Bool.not 1 then return .not (← expression ctx (fuel-1) a[0]!)
  if head e ``BEq.beq 4 then return .equal (← expression ctx (fuel-1) a[2]!) (← expression ctx (fuel-1) a[3]!)
  if head e ``bne 4 then return .different (← expression ctx (fuel-1) a[2]!) (← expression ctx (fuel-1) a[3]!)
  if head e ``Decidable.decide 2 then return ← proposition ctx (fuel-1) a[0]!
  throwError "unsupported scalar expression: {e}"
private partial def proposition (ctx : List (Option ScalarExpr)) (fuel : Nat) (e : Expr) : MetaM ScalarExpr := do
  if fuel == 0 then throwError "scalar proposition depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if e == mkConst ``True then return .boolean true
  if e == mkConst ``False then return .boolean false
  if head e ``Not 1 then return .not (← proposition ctx (fuel-1) a[0]!)
  if head e ``Eq 3 || head e ``Ne 3 then
    if a[0]! == mkSort .zero then
      let left ← proposition ctx (fuel-1) a[1]!
      let right ← proposition ctx (fuel-1) a[2]!
      return if head e ``Eq 3 then .equal left right else .different left right
    if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
      return ← expression ctx (fuel-1) a[1]!
    let left ← expression ctx (fuel-1) a[1]!
    let right ← expression ctx (fuel-1) a[2]!
    return if head e ``Eq 3 then .equal left right else .different left right
  if head e ``LT.lt 4 then return .less (← expression ctx (fuel-1) a[2]!) (← expression ctx (fuel-1) a[3]!)
  if head e ``GT.gt 4 then return .greater (← expression ctx (fuel-1) a[2]!) (← expression ctx (fuel-1) a[3]!)
  throwError "unsupported scalar proposition: {e}"
end
private def condition (ctx : List (Option ScalarExpr)) (fuel : Nat) (e : Expr) : MetaM Condition := do
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return .atom (← expression ctx fuel a[1]!)
  if head e ``LT.lt 4 then return .less (← expression ctx fuel a[2]!) (← expression ctx fuel a[3]!)
  if head e ``GT.gt 4 then return .greater (← expression ctx fuel a[2]!) (← expression ctx fuel a[3]!)
  return .atom (← proposition ctx fuel e)
private partial def reify (ctx : List (Option ScalarExpr)) (locals fuel : Nat) (e : Expr) (returning := false) : MetaM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value)) (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body returning)
  if head e ``ite 5 then return .branch (← condition ctx fuel a[1]!) (← reify ctx locals (fuel-1) a[3]! returning) (← reify ctx locals (fuel-1) a[4]! returning)
  if let some matcher ← matchMatcherApp? e then
    unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.isEmpty && !matcher.alts.isEmpty do
      throwError "unsupported scalar matcher shape"
    let subject ← expression ctx fuel matcher.discrs[0]!
    let info ← getConstInfo matcher.matcherName
    let .forallE _ _ rest _ := info.type | throwError "expected matcher motive"
    let .forallE _ discrType rest _ := rest | throwError "expected matcher discriminant"
    unless (← isDefEq discrType (mkConst ``Aeneas.Std.U32)) do throwError "expected u32 matcher"
    let mut rest := rest
    let mut cases : List (ScalarExpr × Tree) := []
    let mut fallback : Option Tree := none
    for i in [:matcher.alts.size] do
      let .forallE _ altType next _ := rest | throwError "missing matcher alternative type"
      let .forallE _ binderType patternType _ := altType | throwError "unsupported matcher alternative"
      let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit matcher alternative"
      unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
        throwError "unsupported dependent matcher pattern"
      let pattern := patternType.getAppArgs[0]!
      if i+1 == matcher.alts.size then
        unless (← isDefEq binderType (mkConst ``Aeneas.Std.U32)) do throwError "expected scalar fallback binder"
        unless pattern == .bvar 0 do throwError "expected exhaustive scalar fallback"
        fallback := some (← reify (some subject :: ctx) locals (fuel-1) body returning)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk literal alternative"
        cases := cases ++ [(← patternLiteral pattern, ← reify (none :: ctx) locals (fuel-1) body returning)]
      rest := next
    let some result := fallback | throwError "missing scalar fallback"
    return cases.foldr (fun (tag, arm) next => .branch (.atom (.equal subject tag)) arm next) result
  if returning then return .ret (← expression ctx fuel e)
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let .lam _ binderType body .default := continuation | throwError "expected explicit scalar bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (.branch (.atom (← proposition ctx fuel value.getAppArgs[0]!)) (.ret .unit) .assertFail)
        (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body)
    let ty ← scalar binderType
    return .bind ty (← reify ctx locals (fuel-1) value) (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body)
  if head e ``HAdd.hAdd 6 then return .add (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``HSub.hSub 6 then return .sub (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  throwError "unsupported functional operation/effect: {e}"
private def termExpr : ScalarExpr → String
  | .unit => ".unit"
  | .param i => s!"(.param {i})"
  | .local i => s!"(.local {i})"
  | .literal v => s!"(.literal ⟨{v.val}, by decide⟩)"
  | .boolean b => s!"(.boolean {b})"
  | .equal a b => s!"(.equal {termExpr a} {termExpr b})"
  | .different a b => s!"(.different {termExpr a} {termExpr b})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"
  | .not a => s!"(.not {termExpr a})"
private def termCondition : Condition → String
  | .atom a => s!"(.atom {termExpr a})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"
private def typeTerm : Scalar → String | .unit => ".unit" | .u32 => ".u32" | .bool => ".bool"
private def term : Tree → String
  | .ret a => s!"(.ret {termExpr a})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .branch c y n => s!"(.branch {termCondition c} {term y} {term n})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {term body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
private def typeName : Scalar → String | .unit => "Unit" | .u32 => "U32" | .bool => "Bool"
private def valueCtor : Scalar → String | .unit => "Value.unit" | .u32 => "Value.uint" | .bool => "Value.boolean"
private partial def declaration (e t : Expr) (params : List Scalar := []) : MetaM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ _ rest .default =>
      declaration body rest (params ++ [← scalar ty])
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      return (params, ← scalar result.getAppArgs[0]!, ← reify ((params.zipIdx).map (fun (_,i) => some (ScalarExpr.param i))).reverse 0 64 body)
private def validName (s : String) : Bool :=
  s.splitOn "." |>.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !p.toList.head!.isDigit)
def main (args : List String) : IO UInt32 := do
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration name")
  -- Driver-only initialization: matcher metadata is read from the pinned Lean module.
  -- This IO action supplies no theorem or kernel axiom.
  unsafe enableInitializersExecution
  let env ← importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let ((params,result,tree,matchers),_,_) ← (do
    let info ← getConstInfo rootText.toName
    let some value := info.value? | throwError "expected definition"
    let (params,result,tree) ← declaration value info.type
    let mut matchers := []
    for declName in value.getUsedConstants do
      if (← getMatcherInfo? declName).isSome then matchers := matchers ++ [declName]
    return (params,result,tree,matchers) : MetaM (List Scalar × Scalar × Tree × List Name)).toIO
      {fileName := "functional scalar export",fileMap := default} {env := env}
  let names := params.zipIdx |>.map (fun (_,i) => s!"p{i}")
  let binders := params.zip names |>.map (fun (ty,p) => s!"({p} : {typeName ty})")
  let values := params.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
  let source := "_root_." ++ rootText ++ " " ++ String.intercalate " " names
  let paramsTerm := "[" ++ String.intercalate "," (params.map typeTerm) ++ "]"
  let matcherCode := if matchers.isEmpty then "" else "scalar_expand_matchers _root_." ++ rootText ++ "\n  "
  let simpCode := matcherCode ++ "scalar_finish [program, eval, evalWith, evalExpr, equalValues, evalCondition, massert, bne, Bool.beq_eq_decide_eq, _root_." ++ rootText ++ ", pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq, AeneasScalar.u32_cases" ++ "]"
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nset_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasScalarArtifact\n" ++
    "def program : Tree := " ++ term tree ++ "\n" ++
    "theorem source_eq " ++ String.intercalate " " binders ++ " :\n  eval program [" ++ String.intercalate "," values ++ "] =\n" ++
    "    (do return " ++ valueCtor result ++ " (← " ++ source ++ ")) := by\n  " ++
    simpCode ++ "\n" ++
    "theorem json_matches : document " ++ reprStr rootText ++ " " ++ paramsTerm ++ " " ++ typeTerm result ++
    " program = include_str " ++ reprStr reference ++ " := by rfl\nend AeneasScalarArtifact\n" ++
    "#print axioms AeneasScalarArtifact.source_eq\n"
  IO.FS.writeFile output (document rootText params result tree)
  IO.FS.writeFile certificate cert
  return 0
