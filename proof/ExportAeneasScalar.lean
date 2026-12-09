import AeneasScalarTactics
import AeneasCalls
import AeneasNominal
import Lean
import Lean.Meta.Match.MatcherApp.Basic
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
private structure RecordField where
  label : String
  projection : Name
  ty : Scalar
  deriving Inhabited
private structure RecordInfo where
  declName : Name
  ctor : Name
  fields : Array RecordField := #[]
  complete : Bool := false
  erased : Bool := false
  deriving Inhabited
private abbrev ExportM := ReaderT (Array Name) (StateT (Array RecordInfo) MetaM)
private partial def scalar (e : Expr) : ExportM Scalar := do
  let e := e.consumeMData
  if e == mkConst ``Unit then return .unit
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Bool) then return .bool
  let .const declName [] := e | throwError "unsupported functional type: {e}"
  let env ← getEnv
  if (← read).contains declName then
    let info ← getConstInfo declName
    unless info.levelParams.isEmpty && info.type == mkSort (.succ .zero) && info.value? == some (mkConst ``Unit) do
      throwError "nominal metadata does not describe a monomorphic Unit alias"
    let records ← get
    if let some id := records.findIdx? (·.declName == declName) then return .record id
    unless records.size < 256 do throwError "functional record budget exceeded"
    modify (·.push ⟨declName, ``Unit.unit, #[], true, true⟩)
    return .record records.size
  let some structureInfo := getStructureInfo? env declName
    | throwError "unsupported or erased nominal functional type: {e}"
  let .inductInfo info ← getConstInfo declName | throwError "expected structure type"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.ctors.length == 1 && structureInfo.parentInfo.isEmpty do
    throwError "unsupported generic, inherited functional record: {e}"
  let records ← get
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete do throwError "recursive functional record"
    return .record id
  unless records.size < 256 do throwError "functional record budget exceeded"
  let id := records.size
  modify (·.push ⟨declName, info.ctors.head!, #[], false, false⟩)
  let mut fields := #[]
  for index in [:structureInfo.fieldNames.size] do
    let some projection := structureInfo.getProjFn? index | throwError "missing field projection"
    let .forallE _ domain ty .default := (← getConstInfo projection).type
      | throwError "unsupported dependent functional field"
    unless domain == e && !ty.hasLooseBVars do throwError "dependent functional field"
    let label := structureInfo.fieldNames[index]!.getString!
    unless label != "__proto__" && !label.isEmpty && label.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !label.toList.head!.isDigit do
      throwError "unsupported functional field declName"
    let fieldType ← scalar ty
    if let .unit := fieldType then throwError "unsupported unit functional field"
    fields := fields.push ⟨label, projection, fieldType⟩
  modify (fun records => records.set! id ⟨declName, info.ctors.head!, fields, true, false⟩)
  return .record id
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
private def isPlace : ScalarExpr → Bool
  | .unit | .record _ [] | .param _ | .local _ => true
  | .field _ _ base => isPlace base
  | _ => false
mutual
private partial def expression (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) (expected : Option Scalar := none) : ExportM ScalarExpr := do
  if fuel == 0 then throwError "scalar expression depth exceeded"
  let e := e.consumeMData
  if let .bvar i := e then
    let some (some value) := ctx[i]? | throwError "out-of-scope or unsupported scalar value"
    if let some (.record id) := expected then
      if let .record actual := value.2 then
        unless actual == id do throwError "nominal expression type mismatch"
      if let .unit := value.2 then
        if (← get)[id]!.erased then return .record id []
    return value.1
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    let value ← expression ctx (fuel-1) value (some ty)
    unless isPlace value do throwError "expression let requires an immutable place"
    return ← expression (some (value,ty) :: ctx) (fuel-1) body expected
  if e == mkConst ``Unit.unit then
    if let some (.record id) := expected then
      if (← get)[id]!.erased then return .record id []
    return .unit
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
  if let .proj structureName index base := e then
    let .record id ← scalar (mkConst structureName) | throwError "expected nominal projection"
    return .field id index (← expression ctx (fuel-1) base (some (.record id)))
  if let .const declName [] := e.getAppFn then
    let env ← getEnv
    if let some projection := env.getProjectionFnInfo? declName then
      unless projection.numParams == 0 && !projection.fromClass && a.size == 1 do
        throwError "unsupported parameterized projection {declName}, params={projection.numParams}, class={projection.fromClass}, arity={a.size}"
      let .ctorInfo ctor ← getConstInfo projection.ctorName | throwError "expected ctor"
      let .record id ← scalar (mkConst ctor.induct) | throwError "expected record"
      return .field id projection.i (← expression ctx (fuel-1) a[0]! (some (.record id)))
    if let .ctorInfo ctor ← getConstInfo declName then
      let .record id ← scalar (mkConst ctor.induct) | throwError "expected record ctor"
      unless a.size == ctor.numFields do throwError "functional ctor field count"
      let layout := (← get)[id]!
      return .record id (← a.toList.zipIdx.mapM (fun (arg,index) => expression ctx (fuel-1) arg (some layout.fields[index]!.ty)))
  throwError "unsupported scalar expression: {repr e}"
private partial def proposition (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) : ExportM ScalarExpr := do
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
private def condition (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) : ExportM Condition := do
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return .atom (← expression ctx fuel a[1]!)
  if head e ``LT.lt 4 then return .less (← expression ctx fuel a[2]!) (← expression ctx fuel a[3]!)
  if head e ``GT.gt 4 then return .greater (← expression ctx fuel a[2]!) (← expression ctx fuel a[3]!)
  return .atom (← proposition ctx fuel e)
private partial def reify (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) (returning := false) (calls := false) (expected : Option Scalar := none) : ExportM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value (some ty))) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body returning calls expected)
  if head e ``ite 5 then return .branch (← condition ctx fuel a[1]!) (← reify ctx locals (fuel-1) a[3]! returning calls expected) (← reify ctx locals (fuel-1) a[4]! returning calls expected)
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
        fallback := some (← reify (some (subject,.u32) :: ctx) locals (fuel-1) body returning calls expected)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk literal alternative"
        cases := cases ++ [(← patternLiteral pattern, ← reify (none :: ctx) locals (fuel-1) body returning calls expected)]
      rest := next
    let some result := fallback | throwError "missing scalar fallback"
    return cases.foldr (fun (tag, arm) next => .branch (.atom (.equal subject tag)) arm next) result
  if returning then return .ret (← expression ctx fuel e expected)
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let .lam _ binderType body .default := continuation | throwError "expected explicit scalar bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (.branch (.atom (← proposition ctx fuel value.getAppArgs[0]!)) (.ret .unit) .assertFail)
        (← reify (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body false calls expected)
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    unless ← isDefEq alpha binderType do throwError "functional bind signature mismatch"
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false calls (some ty)) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body false calls expected)
  if head e ``HAdd.hAdd 6 then return .add (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``HSub.hSub 6 then return .sub (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  if calls then
    let .const callee [] := e.getAppFn | throwError "expected monomorphic direct functional call"
    let mut signature := (← getConstInfo callee).type
    let mut arguments := []
    for arg in a do
      let .forallE _ ty rest .default := signature | throwError "functional call signature mismatch"
      arguments := arguments ++ [← expression ctx fuel arg (some (← scalar ty))]
      signature := rest.instantiate1 arg
    return .call callee.toString arguments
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
  | .record id fields => s!"(.record {id} [" ++ String.intercalate "," (fields.map termExpr) ++ "])"
  | .field id index base => s!"(.field {id} {index} {termExpr base})"
private def termCondition : Condition → String
  | .atom a => s!"(.atom {termExpr a})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"
private def typeTerm : Scalar → String | .unit => ".unit" | .u32 => ".u32" | .bool => ".bool" | .record id => s!"(.record {id})"
private def term : Tree → String
  | .ret a => s!"(.ret {termExpr a})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .branch c y n => s!"(.branch {termCondition c} {term y} {term n})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {term body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
  | .call callee arguments => s!"(.call {reprStr callee} [" ++ String.intercalate "," (arguments.map termExpr) ++ "])"
private def typeName (records : Array RecordInfo) : Scalar → String | .unit => "Unit" | .u32 => "U32" | .bool => "Bool" | .record id => "_root_." ++ records[id]!.declName.toString
private def valueCtor : Scalar → String | .unit => "Value.unit" | .u32 => "Value.uint" | .bool => "Value.boolean" | .record id => s!"encodeRecord{id}"
private partial def declaration (e t : Expr) (params : List Scalar := []) (calls := false) : ExportM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ signatureTy rest .default =>
      unless ← isDefEq ty signatureTy do throwError "source parameter signature mismatch"
      declaration body rest (params ++ [← scalar signatureTy]) calls
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      let resultType ← scalar result.getAppArgs[0]!
      return (params, resultType, ← reify ((params.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse 0 64 body false calls (some resultType))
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

-- Decode only exact nominal layouts when resolving actual source calls.
private partial def decodePattern (records : Array RecordInfo) (ty : Scalar) (stem : String) (fuel := 256) : IO (String × String) := do
  if fuel == 0 then throw (IO.userError "record codec depth exceeded")
  match ty with
  | .record id =>
      let record := records[id]!
      let fields ← record.fields.toList.zipIdx |>.mapM (fun (field,index) => decodePattern records field.ty s!"{stem}f{index}" (fuel-1))
      return (s!"(Value.record {id} [" ++ String.intercalate "," (fields.map Prod.fst) ++ "])",
        "(_root_." ++ record.ctor.toString ++ " " ++ String.intercalate " " (fields.map Prod.snd) ++ ")")
  | _ => return (s!"({valueCtor ty} {stem})", stem)
private def codecDefinitions (records : Array RecordInfo) : IO String := do
  let mut emitted : List Nat := []
  let mut code := ""
  while emitted.length < records.size do
    let before := emitted.length
    for id in [:records.size] do
      let record := records[id]!
      let ready := record.fields.all (fun f => match f.ty with | .record nested => emitted.contains nested | _ => true)
      if !emitted.contains id && ready then
        let values := record.fields.toList.map (fun f => valueCtor f.ty ++ " (_root_." ++ f.projection.toString ++ " value)")
        let binder := if record.fields.isEmpty then "_value" else "value"
        code := code ++ s!"def encodeRecord{id} ({binder} : _root_.{record.declName}) : Value := Value.record {id} [" ++ String.intercalate "," values ++ "]\n"
        emitted := emitted ++ [id]
    if emitted.length == before then throw (IO.userError "cyclic record codecs")
  return code
private def layoutTerms (records : Array RecordInfo) : String :=
  "[" ++ String.intercalate "," (records.toList.map (fun r => "(" ++ reprStr r.declName.toString ++ ",[" ++
    String.intercalate "," (r.fields.toList.map (fun f => "(" ++ reprStr f.label ++ "," ++ typeTerm f.ty ++ ")")) ++ "])")) ++ "]"

private partial def needsZeroCases (records : Array RecordInfo) (ty : Scalar) (fuel := 256) : Bool :=
  if fuel == 0 then false else match ty with
  | .record id => records[id]!.fields.isEmpty || records[id]!.fields.any (fun f => needsZeroCases records f.ty (fuel-1))
  | _ => false
private partial def calleeProof (records : Array RecordInfo) (bindings : List (Scalar × String)) (indent := 2) : String :=
  let pad := String.ofList (List.replicate indent ' ')
  match bindings with
  | [] => pad ++ "rfl\n"
  | (ty,stem) :: rest =>
    if !needsZeroCases records ty then calleeProof records rest indent else
    match ty with
    | .record id =>
      let record := records[id]!
      if record.fields.isEmpty then pad ++ "cases " ++ stem ++ "\n" ++ calleeProof records rest indent else
      let fields := record.fields.toList.zipIdx.map (fun (field,index) => (field.ty,s!"{stem}f{index}"))
      pad ++ "cases " ++ stem ++ " with\n" ++ pad ++ "| " ++ record.ctor.getString! ++ " " ++
        String.intercalate " " (fields.map Prod.snd) ++ " =>\n" ++ calleeProof records (fields ++ rest) (indent+2)
    | _ => calleeProof records rest indent

-- Each encoder application is checked against its literal bytes once. Parent
-- witnesses rewrite child equalities instead of normalizing their IR again.
private structure EncodingState where
  next : Nat := 0
  code : String := ""
private def stringTerm (value : String) : String :=
  "(String.ofList [" ++ String.intercalate "," (value.toList.map (fun c => s!"Char.ofNat {c.toNat}")) ++ "])"
private def byteWitness (lhs bytes rule : String) (children : List String) : StateM EncodingState String := do
  let currentState : EncodingState ← get
  let witnessName := s!"bytes_chunk{currentState.next}"
  let proofText := if rule.isEmpty then "by rfl\n" else
    "by\n  byte_node " ++ rule ++ " [" ++ String.intercalate "," children ++ "]\n"
  set ({ next := currentState.next+1, code := currentState.code ++ s!"theorem {witnessName} : {lhs} = {stringTerm bytes} := {proofText}" } : EncodingState)
  return witnessName
private partial def bytesExpr (e : ScalarExpr) : StateM EncodingState String := do
  let (rule, children) ← match e with
    | .equal a b => pure ("encodeExpr_equal_bytes", [← bytesExpr a, ← bytesExpr b])
    | .different a b => pure ("encodeExpr_different_bytes", [← bytesExpr a, ← bytesExpr b])
    | .less a b => pure ("encodeExpr_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeExpr_greater_bytes", [← bytesExpr a, ← bytesExpr b])
    | .not a => pure ("encodeExpr_not_bytes", [← bytesExpr a])
    | .field _ _ base => pure ("encodeExpr_field_bytes", [← bytesExpr base])
    | .record _ fields => pure ("encodeExpr_record_bytes", ← fields.mapM bytesExpr)
    | _ => pure ("", [])
  byteWitness ("encodeExpr " ++ termExpr e) (encodeExpr e) rule children
private def bytesCondition (condition : Condition) : StateM EncodingState String := do
  let (rule,children) ← match condition with
    | .atom e => pure ("encodeCondition_atom_bytes", [← bytesExpr e])
    | .less a b => pure ("encodeCondition_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeCondition_greater_bytes", [← bytesExpr a, ← bytesExpr b])
  byteWitness ("encodeCondition " ++ termCondition condition) (encodeCondition condition) rule children
private partial def bytesTree (tree : Tree) : StateM EncodingState String := do
  let (rule,children) ← match tree with
    | .ret e => pure ("encode_ret_bytes", [← bytesExpr e])
    | .add a b => pure ("encode_add_bytes", [← bytesExpr a, ← bytesExpr b])
    | .sub a b => pure ("encode_sub_bytes", [← bytesExpr a, ← bytesExpr b])
    | .branch condition yes no => pure ("encode_branch_bytes", [← bytesCondition condition, ← bytesTree yes, ← bytesTree no])
    | .bind _ value body => pure ("encode_bind_bytes", [← bytesTree value, ← bytesTree body])
    | .call _ arguments => pure ("encode_call_bytes", ← arguments.mapM bytesExpr)
    | _ => pure ("", [])
  byteWitness ("encode " ++ term tree) (encode tree) rule children

private def exportClosed (moduleText rootsText output certificate reference : String) (nominals : Array Name := #[]) (sourceEnv : Option Environment := none) : IO UInt32 := do
  let roots := rootsText.splitOn ","
  unless validName moduleText && !roots.isEmpty && roots.all validName && roots.eraseDups.length == roots.length do
    throw (IO.userError "invalid/duplicate closed scalar roots")
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let ((entries,records),_,_) ← ((do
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
    return entries : ExportM (List ClosedDeclaration)).run nominals |>.run #[]).toIO
      {fileName := "closed functional scalar export",fileMap := default} {env := env}
  for record in records do
    unless validName record.declName.toString do throw (IO.userError "unsupported functional record name")
    let some owner := env.getModuleIdxFor? record.declName | throw (IO.userError "record has no source owner")
    unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
      throw (IO.userError "record is outside selected source module")
  let codecs ← codecDefinitions records
  let codecNames := (List.range records.size).map (fun id => s!"encodeRecord{id}")
  let layouts := layoutTerms records
  let mut programs := ""
  let mut resolver := "def calls : CallResolver\n"
  let mut proofs := ""
  let mut documents := []
  let mut byteProofs := ""
  let mut encodingState : EncodingState := {}
  let mut byteLemmas : List String := []
  for (entry,i) in entries.zipIdx do
    let program := s!"program{i}"
    programs := programs ++ s!"def {program} : Tree := {term entry.tree}\n"
    let names := entry.parameters.zipIdx |>.map (fun (_,j) => s!"p{j}")
    let binders := entry.parameters.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
    let values := entry.parameters.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
    let source := "_root_." ++ entry.callee ++ " " ++ String.intercalate " " names
    let patterns ← entry.parameters.zip names |>.mapM (fun (ty,p) => decodePattern records ty p)
    let decodedSource := "_root_." ++ entry.callee ++ " " ++ String.intercalate " " (patterns.map Prod.snd)
    resolver := resolver ++ "  | " ++ reprStr entry.callee ++ ", [" ++ String.intercalate "," (patterns.map Prod.fst) ++
      "] => do return " ++ valueCtor entry.result ++ " (← " ++ decodedSource ++ ")\n"
    let simps := [program,"calls","evalCalls","evalArguments","evalExpr","equalValues","evalCondition",
      "massert","bne","Bool.beq_eq_decide_eq","pure_tc_eq","bind_tc_eq","UScalar.eq_equiv_bv_eq","AeneasScalar.u32_cases","AeneasScalar.unit_eta"] ++
      entry.matchers.map (fun n => "_root_." ++ n.toString) ++ codecNames ++ ["List.mapM", "List.mapM.loop"]
    proofs := proofs ++ "theorem callee_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " : calls " ++ reprStr entry.callee ++ " [" ++ String.intercalate "," values ++
      "] = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++ calleeProof records (entry.parameters.zip names)
    proofs := proofs ++ "theorem source_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " :\n  evalCalls calls [" ++ String.intercalate "," values ++ "] [] " ++ program ++
      " = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++
      "  conv_rhs => rw [_root_." ++ entry.equation.toString ++ "]\n  scalar_finish [" ++ String.intercalate "," simps ++ "]\n" ++
      "#print axioms source_eq" ++ toString i ++ "\n"
    -- Scalar closed-call documents need the same compositional byte witnesses
    -- as records: whole-document rfl repeatedly normalizes all nested encoders.
    let lemmaName := s!"program_bytes{i}"
    let (bodyLemma, nextState) := (bytesTree entry.tree).run encodingState
    encodingState := nextState
    byteProofs := byteProofs ++ s!"theorem {lemmaName} : encode {program} = {stringTerm (encode entry.tree)} := by simpa only [{program}] using {bodyLemma}\n"
    byteLemmas := byteLemmas ++ [lemmaName]
    documents := documents ++ ["(" ++ reprStr entry.callee ++ ",[" ++ String.intercalate "," (entry.parameters.map typeTerm) ++
      "]," ++ typeTerm entry.result ++ "," ++ program ++ ")"]
  resolver := resolver ++ "  | _, _ => .fail .undef\n"
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasCalls\nimport AeneasEncoding\n" ++
    "set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n" ++
    "open Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasCallsArtifact\n" ++ codecs ++ programs ++ resolver ++ proofs ++ encodingState.code ++ byteProofs ++
    "theorem json_matches : documentWithRecords " ++ layouts ++ " [" ++ String.intercalate "," documents ++ "] = include_str " ++ reprStr reference ++
    (" := by\n  byte_string_prepare\n  (conv_lhs => simp only [documentWithRecords, documentMany, declarationJSON, List.map, List.isEmpty, encodeScalar," ++ String.intercalate "," byteLemmas ++ "])\n  byte_string_finish\n") ++ "end AeneasCallsArtifact\n" ++ "#print axioms AeneasCallsArtifact.json_matches\n"
  IO.FS.writeFile output (documentWithRecords (records.toList.map (fun r => (r.declName.toString,r.fields.toList.map (fun f => (f.label,f.ty))))) (entries.map (fun e => (e.callee,e.parameters,e.result,e.tree))))
  IO.FS.writeFile certificate cert
  return 0

private def exportOne (args : List String) (sourceEnv : Option Environment := none) : IO UInt32 := do
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--nominal-types", translation, source] := args then
    return ← exportClosed moduleText roots output certificate reference (← AeneasNominal.load moduleText translation source) sourceEnv
  if let [moduleText, roots, output, certificate, reference, "--closed-calls"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration callee")
  -- Driver-only initialization: matcher metadata is read from the pinned Lean module.
  -- This IO action supplies no theorem or kernel axiom.
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let (((params,result,tree,matchers),records),_,_) ← ((do
    let info ← getConstInfo rootText.toName
    let some value := info.value? | throwError "expected definition"
    let (params,result,tree) ← declaration value info.type
    let mut matchers := []
    for declName in value.getUsedConstants do
      if (← getMatcherInfo? declName).isSome then matchers := matchers ++ [declName]
    return (params,result,tree,matchers) : ExportM (List Scalar × Scalar × Tree × List Name)).run #[] |>.run #[]).toIO
      {fileName := "functional scalar export",fileMap := default} {env := env}
  unless records.isEmpty do throw (IO.userError "record exports require --closed-calls whole-unit certificates")
  let names := params.zipIdx |>.map (fun (_,i) => s!"p{i}")
  let binders := params.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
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


/- Batching reuses only the imported immutable source environment. It produces the
same individual certificates; no source theorem or byte check is cached here. -/
def main (args : List String) : IO UInt32 := do
  if let ["--batch", moduleText, requestsPath, reportPath] := args then
    unless validName moduleText do throw (IO.userError "invalid batch source module")
    let requests ← match Json.parse (← IO.FS.readFile requestsPath) >>= fromJson? (α := List (List String)) with
      | .ok requests => pure requests
      | .error message => throw (IO.userError message)
    unless !requests.isEmpty && requests.length ≤ 256 && requests.all (fun request => request.head? == some moduleText) do
      throw (IO.userError "batch requires 1..256 requests for one source module")
    unsafe enableInitializersExecution
    let environment ← importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
    let mut results := #[]
    for request in requests do
      let result ← try
        let code ← exportOne request (some environment)
        pure (Json.mkObj [("exit_code", toJson code.toNat), ("error", toJson "")])
      catch error =>
        pure (Json.mkObj [("exit_code", toJson (1 : Nat)), ("error", toJson (toString error))])
      results := results.push result
    IO.FS.writeFile reportPath (Json.compress (.arr results))
    return 0
  exportOne args
