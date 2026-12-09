import AeneasScalarTactics
import AeneasCalls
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
private partial def reify (ctx : List (Option ScalarExpr)) (locals fuel : Nat) (e : Expr) (returning := false) (calls := false) : MetaM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value)) (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body returning calls)
  if head e ``ite 5 then return .branch (← condition ctx fuel a[1]!) (← reify ctx locals (fuel-1) a[3]! returning calls) (← reify ctx locals (fuel-1) a[4]! returning calls)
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
        fallback := some (← reify (some subject :: ctx) locals (fuel-1) body returning calls)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk literal alternative"
        cases := cases ++ [(← patternLiteral pattern, ← reify (none :: ctx) locals (fuel-1) body returning calls)]
      rest := next
    let some result := fallback | throwError "missing scalar fallback"
    return cases.foldr (fun (tag, arm) next => .branch (.atom (.equal subject tag)) arm next) result
  if returning then return .ret (← expression ctx fuel e)
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true calls
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let .lam _ binderType body .default := continuation | throwError "expected explicit scalar bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (.branch (.atom (← proposition ctx fuel value.getAppArgs[0]!)) (.ret .unit) .assertFail)
        (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body false calls)
    let ty ← scalar binderType
    return .bind ty (← reify ctx locals (fuel-1) value false calls) (← reify (some (.local locals) :: ctx) (locals+1) (fuel-1) body false calls)
  if head e ``HAdd.hAdd 6 then return .add (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``HSub.hSub 6 then return .sub (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  if calls then
    let .const callee [] := e.getAppFn | throwError "expected monomorphic direct functional call"
    return .call callee.toString (← a.toList.mapM (expression ctx fuel))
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
  | .call callee arguments => s!"(.call {reprStr callee} [" ++ String.intercalate "," (arguments.map termExpr) ++ "])"
private def typeName : Scalar → String | .unit => "Unit" | .u32 => "U32" | .bool => "Bool"
private def valueCtor : Scalar → String | .unit => "Value.unit" | .u32 => "Value.uint" | .bool => "Value.boolean"
private partial def declaration (e t : Expr) (params : List Scalar := []) (calls := false) : MetaM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ _ rest .default =>
      declaration body rest (params ++ [← scalar ty]) calls
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      return (params, ← scalar result.getAppArgs[0]!, ← reify ((params.zipIdx).map (fun (_,i) => some (ScalarExpr.param i))).reverse 0 64 body false calls)
private def validName (s : String) : Bool :=
  s.splitOn "." |>.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !p.toList.head!.isDigit)
private def callees : Tree → List String
  | .call callee _ => [callee]
  | .branch _ yes no => callees yes ++ callees no
  | .bind _ value body => callees value ++ callees body
  | _ => []

-- Read an actual kernel theorem's right-hand side; validate that its left-hand
-- side is this declaration applied to all binders in signature order.
private partial def equationBody (callee : Name) (type : Expr) (depth := 0) : MetaM Expr := do
  match type.consumeMData with
  | .forallE binder ty rest info => return .lam binder ty (← equationBody callee rest (depth+1)) info
  | eq =>
      unless head eq ``Eq 3 do throwError "expected source unfolding equality"
      let lhs := eq.getAppArgs[1]!
      unless lhs.getAppFn == mkConst callee && lhs.getAppArgs.toList == (List.range depth).reverse.map Expr.bvar do
        throwError "unfolding equation does not preserve source signature positions"
      return eq.getAppArgs[2]!

private structure ClosedDeclaration where
  callee : String
  parameters : List Scalar
  result : Scalar
  tree : Tree
  equation : Name
  matchers : List Name

private def exportClosed (moduleText rootsText output certificate reference : String) : IO UInt32 := do
  let roots := rootsText.splitOn ","
  unless validName moduleText && !roots.isEmpty && roots.all validName && roots.eraseDups.length == roots.length do
    throw (IO.userError "invalid/duplicate closed scalar roots")
  unsafe enableInitializersExecution
  let env ← importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let (entries,_,_) ← (do
    let mut pending := roots
    let mut entries : List ClosedDeclaration := []
    let mut index := 0
    while index < pending.length do
      if pending.length > 256 then throwError "functional function budget exceeded"
      let callee := pending[index]!.toName
      let environment ← getEnv
      let some owner := environment.getModuleIdxFor? callee | throwError "source declaration has no imported owner"
      unless environment.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throwError "callee is outside selected source module: {callee}"
      let info ← getConstInfo callee
      unless info.levelParams.isEmpty do throwError "polymorphic source declaration"
      let some eqn ← getUnfoldEqnFor? callee (nonRec := true) | throwError "source has no unfolding theorem"
      let body ← equationBody callee (← getConstInfo eqn).type
      unless ← isDefEq (← inferType body) info.type do throwError "source unfolding signature mismatch"
      let (params,result,tree) ← declaration body info.type [] true
      let mut matchers := []
      for used in body.getUsedConstants do
        if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
      entries := entries ++ [⟨callee.toString, params, result, tree, eqn, matchers⟩]
      for dependency in callees tree do
        unless validName dependency do throwError "invalid functional callee callee"
        unless pending.contains dependency do pending := pending ++ [dependency]
      index := index+1
    return entries : MetaM (List ClosedDeclaration)).toIO
      {fileName := "closed functional scalar export",fileMap := default} {env := env}
  let mut programs := ""
  let mut resolver := "def calls : CallResolver\n"
  let mut proofs := ""
  let mut documents := []
  for (entry,i) in entries.zipIdx do
    let program := s!"program{i}"
    programs := programs ++ s!"def {program} : Tree := {term entry.tree}\n"
    let names := entry.parameters.zipIdx |>.map (fun (_,j) => s!"p{j}")
    let binders := entry.parameters.zip names |>.map (fun (ty,p) => s!"({p} : {typeName ty})")
    let values := entry.parameters.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
    let source := "_root_." ++ entry.callee ++ " " ++ String.intercalate " " names
    resolver := resolver ++ "  | " ++ reprStr entry.callee ++ ", [" ++ String.intercalate "," values ++
      "] => do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")\n"
    let simps := [program,"calls","evalCalls","evalArguments","evalExpr","equalValues","evalCondition",
      "massert","bne","Bool.beq_eq_decide_eq","pure_tc_eq","bind_tc_eq","UScalar.eq_equiv_bv_eq","AeneasScalar.u32_cases"] ++
      entry.matchers.map (fun n => "_root_." ++ n.toString)
    proofs := proofs ++ "theorem callee_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " : calls " ++ reprStr entry.callee ++ " [" ++ String.intercalate "," values ++
      "] = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by rfl\n"
    proofs := proofs ++ "theorem source_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " :\n  evalCalls calls [" ++ String.intercalate "," values ++ "] [] " ++ program ++
      " = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++
      "  conv_rhs => rw [_root_." ++ entry.equation.toString ++ "]\n  scalar_finish [" ++ String.intercalate "," simps ++ "]\n" ++
      "#print axioms source_eq" ++ toString i ++ "\n"
    documents := documents ++ ["(" ++ reprStr entry.callee ++ ",[" ++ String.intercalate "," (entry.parameters.map typeTerm) ++
      "]," ++ typeTerm entry.result ++ "," ++ program ++ ")"]
  resolver := resolver ++ "  | _, _ => .fail .undef\n"
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasCalls\n" ++
    "set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n" ++
    "open Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasCallsArtifact\n" ++ programs ++ resolver ++ proofs ++
    "theorem json_matches : documentMany [" ++ String.intercalate "," documents ++ "] = include_str " ++ reprStr reference ++
    " := by rfl\nend AeneasCallsArtifact\n"
  IO.FS.writeFile output (documentMany (entries.map (fun e => (e.callee,e.parameters,e.result,e.tree))))
  IO.FS.writeFile certificate cert
  return 0

def main (args : List String) : IO UInt32 := do
  if let [moduleText, roots, output, certificate, reference, "--closed-calls"] := args then
    return ← exportClosed moduleText roots output certificate reference
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration callee")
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
