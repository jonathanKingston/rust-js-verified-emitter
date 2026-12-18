import AeneasScalarTactics
import AeneasCalls
import AeneasVectorRemove
import AeneasNominal
import AeneasScalarMatcher
import Lean
import Lean.Meta.Match.MatcherApp.Basic
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
-- The two comparisons choose different operands on ties. Exercise the
-- same wrapped result as the generated source proof for Ord::max.
open Aeneas Aeneas.Std in
example (a b : U32) :
    (if b.val ≤ a.val then Result.ok (Value.uint a) else Result.ok (Value.uint b)) =
      Result.ok (Value.uint (core.cmp.impls.OrdU32.max a b)) := by
  scalar_order_finish [core.cmp.impls.OrdU32.max]

private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
/-- The library definitions behind `Ord::min`/`max`/`clamp` on u32. -/
private def ordNames : List Name :=
  [``Aeneas.Std.core.cmp.impls.OrdU32.min, ``Aeneas.Std.core.cmp.impls.OrdU32.max,
   ``Aeneas.Std.core.cmp.impls.OrdU32.clamp, ``Aeneas.Std.UScalar.clamp]

/-- A Rust scalar `const` item: Aeneas makes it a closed irreducible definition whose body is a
literal. The exporter reads it as that literal and the source proof unfolds it. -/
private def literalConst? (declName : Name) : MetaM (Option Expr) := do
  let some (.defnInfo info) := (← getEnv).find? declName | return none
  let v := info.value.consumeMData
  if info.levelParams.isEmpty && (head v ``Aeneas.Std.U32.ofNat 2 || head v ``Aeneas.Std.U8.ofNat 2 ||
      v == mkConst ``Bool.true || v == mkConst ``Bool.false) then return some v
  return none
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
  product : Bool := false
  -- A payload enum is lowered to a record: slot 0 is the variant index and
  -- each variant owns its own field slots. Empty for structures.
  variants : Array (Name × Array Nat) := #[]
  deriving Inhabited
private structure EnumInfo where
  declName : Name
  observer : Name
  constructors : Array (Name × Nat)
  deriving Inhabited
private structure ExportState where
  records : Array RecordInfo := #[]
  enums : Array EnumInfo := #[]
  optionalRecords : List Nat := []
  usesWordArray : Bool := false
  /-- Generic source functions and trait instances inlined at closed type and
  instance arguments; their definitions join every source proof's simp set. -/
  inlined : List Name := []
  reassociated : Bool := false
  substitutedOk : Bool := false
private structure ExportContext where
  nominals : Array Name := #[]
  sourceTarget : Option AeneasSourceTarget.Header := none
  borrowedText : Bool := false
  vectorAppend : Bool := false
  privateOptionalU32 : Bool := false
  privateVectorLength : Bool := false
  privateEnumResult : Bool := false
  privateEnumMatch : Bool := false
  privateStrLiterals : Bool := false
  privateOptionalRecord : Bool := false
  privateOptionalU32Match : Bool := false
  privateVectorIndex : Bool := false
  privateNestedOptionalRecord : Bool := false
  signedFields : Bool := false
  liveIndex : Bool := false
  liveUpdate : Bool := false
  signedCasts : Bool := false
  optionValues : Bool := false
  signedStores : Bool := false
  optionResults : Bool := false
  resultInputs : Bool := false
  textResults : Bool := false
  realReads : Bool := false
  frontRemove : Option Name := none
  payloadEnums : Bool := false
  sourceModule : Name := .anonymous
  inlineRecordCalls : Bool := false
private abbrev ExportM := ReaderT ExportContext (StateT ExportState MetaM)
private def getRecords : ExportM (Array RecordInfo) := return (← get).records
private def modifyRecords (f : Array RecordInfo → Array RecordInfo) : ExportM Unit :=
  modify (fun state => {state with records := f state.records})
private def getEnums : ExportM (Array EnumInfo) := return (← get).enums
private def admitEnum (e : Expr) (declName : Name) : ExportM Scalar := do
  if let some id := (← getEnums).findIdx? (·.declName == declName) then return .enumeration id
  let .inductInfo info ← getConstInfo declName | throwError "expected fieldless enum"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.type == mkSort (.succ .zero) && !info.ctors.isEmpty && info.ctors.length ≤ 256 do throwError "unsupported functional enum shape"
  let u32 := mkConst ``Aeneas.Std.U32
  let instanceType := mkApp2 (mkConst ``Aeneas.Std.Discriminant [.zero,.zero]) e u32
  let instanceValue ← synthInstance? instanceType
  let some (.const observer []) := instanceValue.map Expr.consumeMData | throwError "functional enum requires a closed U32 discriminant observer"
  let mut constructors := #[]
  let mut seen : List Nat := []
  for ctor in info.ctors do
    let ctorInfo ← getConstInfoCtor ctor
    unless ctorInfo.induct == declName && ctorInfo.numParams == 0 && ctorInfo.numFields == 0 &&
        ctorInfo.levelParams.isEmpty do
      throwError "unsupported functional enum constructor"
    unless ← isDefEq ctorInfo.type e do throwError "functional enum constructor identity mismatch"
    let read := mkAppN (mkConst ``Aeneas.Std.Discriminant.read_discriminant [.zero,.zero])
      #[e,u32,mkConst observer,mkConst ctor]
    let value ← mkAppM ``Aeneas.Std.UScalar.val #[read]
    let reduced ← withTransparency .all (whnf value)
    let some tag ← getNatValue? reduced | throwError "functional enum observation did not reduce to a numeral"
    unless tag < 4294967296 && !seen.contains tag do throwError "duplicate or out-of-range functional enum observation"
    seen := tag :: seen
    constructors := constructors.push (ctor,tag)
  let enums ← getEnums
  unless enums.size < 256 do throwError "functional enum budget exceeded"
  unless enums.toList.foldl (fun n info => n + info.constructors.size) 0 + constructors.size ≤ 256 do
    throwError "functional enum observation budget exceeded"
  modify (fun state => {state with enums := state.enums.push ⟨declName,observer,constructors⟩})
  return .enumeration enums.size
private def elementScalar : VectorElement → Scalar
  | .i32 => .i32 | .f64 => .f64
  | .u32 => .u32 | .u8 => .u8 | .bool => .bool | .string => .string | .record id => .record id

private def optionalShape (records : Array RecordInfo) (nested : Bool) :
    Nat → Scalar → Except String OptionalField
  | 0, _ => .error "private optional record layout is too deep"
  | _+1, .u32 => .ok .u32
  | _+1, .u8 => .ok .u8
  | _+1, .bool => .ok .bool
  | _+1, .string => .ok .string
  | depth+1, .record id => do
    unless nested do throw "private optional record requires a flat scalar nominal record"
    let some record := records[id]? | throw "private optional record has an unknown layout"
    unless record.complete && !record.product && !record.erased do
      throw "private optional record requires a nominal nested layout"
    return .record id (← record.fields.toList.mapM (fun field => optionalShape records nested depth field.ty))
  | depth+1, .vector element => do
    unless nested do throw "private optional record requires a flat scalar nominal record"
    return .vector element (← optionalShape records nested depth (elementScalar element))
  | _+1, _ => .error "private optional record requires a flat scalar nominal record"

private def optionalShapes (records : Array RecordInfo) (nested : Bool) (id : Nat) :
    Except String (List OptionalField) := do
  let some record := records[id]? | throw "private optional record has an unknown layout"
  unless record.complete && !record.product && !record.erased do
    throw "private optional record requires a flat scalar nominal record"
  record.fields.toList.mapM fun field => optionalShape records nested 16 field.ty

private def checkedOptionalShapes (id : Nat) : ExportM (List OptionalField) := do
  match optionalShapes (← getRecords) (← read).privateNestedOptionalRecord id with
  | .ok shape => return shape
  | .error error => throwError error

-- Payload enum fields are restricted to closed primitive scalars, so the
-- record lowering needs no recursion and every slot has a literal default.
private def payloadFieldScalar (ty : Expr) : ExportM Scalar := do
  if ← isDefEq ty (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq ty (mkConst ``Aeneas.Std.U8) then return .u8
  if ← isDefEq ty (mkConst ``Bool) then return .bool
  throwError "payload enum fields must be u32, u8 or bool: {ty}"
private def admitPayloadEnum (declName : Name) (info : InductiveVal) (ctors : Array ConstructorVal) : ExportM Scalar := do
  let records ← getRecords
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete && !records[id]!.variants.isEmpty do throwError "payload enum identity mismatch"
    return .record id
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty && !info.isRec &&
      info.type == mkSort (.succ .zero) && ctors.size ≤ 256 do
    throwError "unsupported payload enum shape"
  unless records.size < 256 do throwError "functional record budget exceeded"
  let mut fields : Array RecordField := #[⟨"tag", .anonymous, .u32⟩]
  let mut variants := #[]
  for ctor in ctors do
    unless ctor.numParams == 0 do throwError "unsupported parameterized payload enum constructor"
    let .str _ short := ctor.name | throwError "unsupported payload enum constructor name"
    unless !short.isEmpty && short.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !short.toList.head!.isDigit do
      throwError "unsupported payload enum constructor name"
    let mut ty := ctor.type
    let mut slots := #[]
    for index in [:ctor.numFields] do
      let .forallE _ domain body .default := ty | throwError "unsupported payload enum constructor field"
      unless !body.hasLooseBVars && !domain.hasLooseBVars do throwError "dependent payload enum field"
      slots := slots.push fields.size
      fields := fields.push ⟨short ++ "_" ++ toString index, .anonymous, ← payloadFieldScalar domain⟩
      ty := body
    unless ty == mkConst declName do throwError "payload enum constructor result mismatch"
    variants := variants.push (ctor.name, slots)
  modifyRecords (·.push ⟨declName, ctors[0]!.name, fields, true, false, false, variants⟩)
  return .record records.size
private def payloadSlotDefault : Scalar → ExportM ScalarExpr
  | .u32 => return .literal ⟨0, by decide⟩
  | .u8 => return .byteLiteral ⟨0, by decide⟩
  | .bool => return .boolean false
  | _ => throwError "payload enum slot has no default"
private partial def scalar (e : Expr) (fuel := 257) : ExportM Scalar := do
  if fuel == 0 then throwError "functional type depth exceeded"
  let e := e.consumeMData
  -- Registered identities must be checked before primitive equality or
  -- structural product normalization can erase their nominal metadata link.
  if let .const declName [] := e then
    if (← read).nominals.contains declName then
      let info ← getConstInfo declName
      unless info.levelParams.isEmpty && info.type == mkSort (.succ .zero) && info.value? == some (mkConst ``Unit) do
        throwError "nominal metadata does not describe a monomorphic Unit alias"
      let records ← getRecords
      if let some id := records.findIdx? (·.declName == declName) then return .record id
      unless records.size < 256 do throwError "functional record budget exceeded"
      modifyRecords (·.push ⟨declName, ``Unit.unit, #[], true, true, false, #[]⟩)
      return .record records.size
  if e == mkConst ``Unit then return .unit
  -- A closure that captures nothing: Aeneas gives it a reducible alias of `Unit`.
  if let .const aliasName [] := e then
    -- Only a closure's state (`f.closure`, `f.closure_1`): an empty record erased to a
    -- `Unit` alias stays refused.
    let closureState := match aliasName with
      | .str _ last => last == "closure" || last.startsWith "closure_"
      | _ => false
    if closureState && (← isReducible aliasName) &&
        (← getConstInfo aliasName).value? == some (mkConst ``Unit) then return .unit
  let policy ← read
  if policy.realReads && e == mkConst ``UInt64 then return .f64
  if (policy.signedFields || policy.liveIndex || policy.liveUpdate || policy.signedCasts || policy.optionValues || policy.signedStores || policy.resultInputs) && e == mkConst ``Aeneas.Std.I32 then
    return .i32
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Aeneas.Std.U8) then return .u8
  if ← isDefEq e (mkConst ``Aeneas.Std.U64) then return .u64
  if ← isDefEq e (mkConst ``Bool) then return .bool
  if e == mkConst ``Aeneas.Std.Str && (← read).borrowedText then return .str
  if ← isDefEq e (mkConst ``String) then return .string
  if ← isDefEq e (mkConst ``Aeneas.Std.Usize) then
    unless (← read).sourceTarget.isSome do
      throwError "unsupported or erased nominal functional type: {e}"
    return .usize
  if head e ``Aeneas.Std.Slice 1 then
    unless ← isDefEq e.getAppArgs[0]! (mkConst ``Aeneas.Std.U8) do
      throwError "unsupported byte slice element type"
    unless (← read).sourceTarget.isSome do throwError "byte slice requires source target provenance"
    return .bytes
  if head e ``Option 1 then
    let payloadType := e.getAppArgs[0]!
    if (← read).privateOptionalU32 && (← isDefEq payloadType (mkConst ``Aeneas.Std.U32)) then
      return .optionalU32
    if (← read).privateOptionalRecord then
      let .record id ← scalar payloadType (fuel-1)
        | throwError "private optional record requires a nominal record payload"
      let _ ← checkedOptionalShapes id
      modify (fun state => {state with optionalRecords := (state.optionalRecords ++ [id]).eraseDups})
      return .optionalRecord id
    let payload ← scalar payloadType (fuel-1)
    unless payload == .u32 || payload == .u8 || payload == .bool ||
        (policy.liveIndex && (payload == .vector .u32 || payload == .vector .bool)) ||
        (policy.optionValues && (payload == .i32 || payload == .string)) do
      throwError "unsupported option payload type"
    return .option payload
  if (policy.optionResults || policy.resultInputs || policy.textResults) && head e ``Aeneas.Std.core.result.Result 2 then
    let success ← scalar e.getAppArgs[0]! (fuel-1)
    let failure ← scalar e.getAppArgs[1]! (fuel-1)
    if policy.textResults then
      unless success == .string && failure == .u32 do
        throwError "expected a Rust Result with owned text and a u32 error"
      return .result success failure
    unless [success, failure].all (fun ty =>
        ty == .u32 || ty == .bool || (policy.resultInputs && (ty == .i32 || (ty matches .record _)))) do
      throwError "expected scalar Rust Result arms"
    return .result success failure
  if (← read).privateEnumResult && head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    unless args[1]! == mkConst ``Unit do throwError "private enum result requires a Unit error"
    let .enumeration id ← scalar args[0]! (fuel-1)
      | throwError "private enum result requires a checked fieldless enum success type"
    return .enumResult id
  -- Plain results carry integer or Boolean arms. Checked enum matches also admit TryFrom.
  if head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    let ok ← scalar args[0]! (fuel-1)
    let err ← scalar args[1]! (fuel-1)
    unless [ok, err].all (fun p => p == .u32 || p == .u8 || p == .bool ||
        (policy.payloadEnums && (p == .unit || (p matches .enumeration _)))) do
      -- TryFrom is checked with --scalar-enum-match. A private enum result
      -- must still require its decoder outside the checked match profile.
      throwError "unsupported functional type: {e}"
    return .result ok err
  if head e ``Aeneas.Std.alloc.vec.Vec 1 then
    let element ← scalar e.getAppArgs[0]! (fuel-1)
    let element ← match element with
      | .u32 => pure VectorElement.u32 | .u8 => pure .u8
      | .i32 =>
        unless policy.liveIndex || policy.liveUpdate do throwError "unsupported functional vector element type"
        pure .i32
      | .f64 => pure .f64
      | .bool => pure .bool | .string => pure .string | .record id => pure (.record id)
      | _ => throwError "unsupported functional vector element type"
    return .vector element
  -- Products are structural intermediate values, distinct from nominal records.
  -- Intern their admitted component types into the same immutable aggregate IR.
  let product ← withTransparency .reducible (whnf e)
  if head product ``Prod 2 then
    let left ← scalar product.getAppArgs[0]! (fuel-1)
    let right ← scalar product.getAppArgs[1]! (fuel-1)
    if let .unit := left then throwError "unsupported unit product component"
    if let .unit := right then throwError "unsupported unit product component"
    let records ← getRecords
    if let some id := records.findIdx? (fun r => r.product && r.fields.size == 2 &&
        encodeScalar r.fields[0]!.ty == encodeScalar left &&
        encodeScalar r.fields[1]!.ty == encodeScalar right) then return .record id
    unless records.size < 256 do throwError "functional record budget exceeded"
    let env ← getEnv
    let mut next := records.size
    let mut label := ("_product" ++ toString next).toName
    while env.contains label || records.any (·.declName == label) do
      next := next+1
      label := ("_product" ++ toString next).toName
    modifyRecords (·.push ⟨label, ``Prod.mk,
      #[⟨"fst", ``Prod.fst, left⟩, ⟨"snd", ``Prod.snd, right⟩], true, false, true, #[]⟩)
    return .record records.size
  let .const declName [] := e | throwError "unsupported functional type: {e}"
  let env ← getEnv
  let some structureInfo := getStructureInfo? env declName | do
    if let .inductInfo info ← getConstInfo declName then
      if (← read).payloadEnums then
        let mut ctors := #[]
        for ctor in info.ctors do
          let .ctorInfo ctorInfo ← getConstInfo ctor | throwError "expected payload enum constructor"
          ctors := ctors.push ctorInfo
        if ctors.any (·.numFields > 0) then
          return ← admitPayloadEnum declName info ctors
      return ← admitEnum e declName
    throwError "unsupported or erased nominal functional type: {e}"
  let .inductInfo info ← getConstInfo declName | throwError "expected structure type"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.ctors.length == 1 && structureInfo.parentInfo.isEmpty do
    throwError "unsupported generic, inherited functional record: {e}"
  let records ← getRecords
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete do throwError "recursive functional record"
    return .record id
  unless records.size < 256 do throwError "functional record budget exceeded"
  let id := records.size
  modifyRecords (·.push ⟨declName, info.ctors.head!, #[], false, false, false, #[]⟩)
  let mut fields := #[]
  for index in [:structureInfo.fieldNames.size] do
    let some projection := structureInfo.getProjFn? index | throwError "missing field projection"
    let .forallE _ domain ty .default := (← getConstInfo projection).type
      | throwError "unsupported dependent functional field"
    unless domain == e && !ty.hasLooseBVars do throwError "dependent functional field"
    let label := structureInfo.fieldNames[index]!.getString!
    unless label != "__proto__" && !label.isEmpty && label.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !label.toList.head!.isDigit do
      throwError "unsupported functional field declName"
    let fieldType ← scalar ty (fuel-1)
    if let .unit := fieldType then throwError "unsupported unit functional field"
    fields := fields.push ⟨label, projection, fieldType⟩
  modifyRecords (fun records => records.set! id ⟨declName, info.ctors.head!, fields, true, false, false, #[]⟩)
  return .record id
private def isPlace : ScalarExpr → Bool
  | .unit | .record _ [] | .vectorEmpty _ | .enumLiteral .. | .optionalU32None | .enumResultErr _
  | .optionalRecordNone _
  | .param _ | .local _ | .strLiteral .. => true
  | .field _ _ base => isPlace base
  | .enumTag _ value => isPlace value
  | _ => false
-- Reconstruct only the types of already reified immutable operands. Unknown
-- places refuse; this is not a source-level type-preservation proof.
private def operandType (ctx : List (Option (ScalarExpr × Scalar))) (value : ScalarExpr) : ExportM Scalar := do
  match value with
  | .param index =>
    let some ty := ctx.findSome? (fun entry => match entry with
      | some (.param actual, ty) => if actual == index then some ty else none
      | _ => none) | throwError "missing parameter type fact"
    return ty
  | .local index =>
    let some ty := ctx.findSome? (fun entry => match entry with
      | some (.local actual, ty) => if actual == index then some ty else none
      | _ => none) | throwError "missing local type fact"
    return ty
  | .record id _ => return .record id
  | .vectorEmpty element => return .vector element
  | .enumLiteral id _ => return .enumeration id
  | .enumTag .. => return .u32
  | .optionalU32None | .optionalU32Some _ => return .optionalU32
  | .optionalRecordNone id | .optionalRecordSome id _ _ => return .optionalRecord id
  | .enumResultOk id _ | .enumResultErr id => return .enumResult id
  | .strLiteral .. => return .str
  | .field id index _ =>
    let some field := (← getRecords)[id]!.fields[index]? | throwError "unknown aggregate field"
    return field.ty
  | .unit => return .unit
  | .literal _ => return .u32
  | .signedLiteral .. => return .i32
  | .byteLiteral _ => return .u8
  | .longLiteral _ => return .u64
  | .longCmp .. => return .bool
  | .cast target _ => return target
  | .byteSliceLength _ | .vectorLength _ _ => return .usize
  | .none payload => return .option payload
  | .some value => return .option (← operandType ctx value)
  | .resultOk err value => return .result (← operandType ctx value) err
  | .resultErr ok value => return .result ok (← operandType ctx value)
  | .boolean _ | .equal .. | .different .. | .less .. | .greater .. | .lessEqual .. | .greaterEqual .. | .not _ => return .bool
  | .word .. | .wrap .. | .complement _ => return .u32

-- New text/vector types are value/codec groundwork, not an operation policy.
private def refuseCollectionComparison (ctx : List (Option (ScalarExpr × Scalar)))
    (left right : ScalarExpr) : ExportM Unit := do
  for value in [left, right] do
    match ← operandType ctx value with
    | .string | .str | .vector _ => throwError "functional string/vector operations require separate lowering"
    | .enumeration _ => throwError "functional enum operations require separate lowering"
    | .optionalU32 => throwError "functional optional u32 operations require separate lowering"
    | .option _ => throwError "functional option comparisons are unsupported"
    | .result .. => throwError "functional result comparisons are unsupported"
    | .optionalRecord _ => throwError "functional optional record comparisons are unsupported"
    | .enumResult _ => throwError "functional enum result operations require separate lowering"
    | _ => pure ()
-- Retain nominal/type reconstruction before admitting the two fixed widths.
-- This checks only already reified operands, not general source preservation.
private def matcherScalar (discrType : Expr) : ExportM Scalar := do
  let ty ← scalar discrType
  match ty with
  | .u8 | .u32 => return ty
  | .optionalU32 =>
    if (← read).privateOptionalRecord then throwError "functional optional u32 matcher requires separate lowering"
    else throwError "expected u8/u32 matcher"
  | .enumeration _ =>
    if (← read).privateEnumResult then throwError "functional fieldless enum matcher requires separate lowering"
    else throwError "expected u8/u32 matcher"
  | _ => throwError "expected u8/u32 matcher"
private def checkMatcherSubject (ctx : List (Option (ScalarExpr × Scalar)))
    (subject : ScalarExpr) (ty : Scalar) : ExportM Unit := do
  AeneasScalarMatcher.requireSubject (← operandType ctx subject) ty

-- Eta expansion preserves the sequencing of bind. Tuple destructuring is then
-- normalized by the explicit, pure Aeneas uncurry rule below.
private def continuationLambda (alpha continuation : Expr) : Expr :=
  let continuation := continuation.consumeMData.headBeta
  if continuation.isLambda then continuation
  else .lam `_bound alpha
    (mkApp (continuation.liftLooseBVars 0 1) (.bvar 0)) .default
private def uncurryApplication (e : Expr) : Option Expr :=
  if head e ``Aeneas.Std.uncurry 5 then
    let args := e.getAppArgs
    some (mkApp2 args[3]! (mkProj ``Prod 0 args[4]!) (mkProj ``Prod 1 args[4]!)).headBeta
  else none

private def borrowedTextCall (callee : Name) : MetaM (Option TextOp) := do
  let value := (← getConstInfo callee).value?.map Expr.consumeMData
  let pointsTo (builtin : Name) := callee == builtin || value == some (mkConst builtin)
  if pointsTo ``AeneasBorrowedText.isEmpty then return some .isEmpty
  if pointsTo ``AeneasBorrowedText.toOwned then return some .toOwned
  if pointsTo ``AeneasBorrowedText.trim then return some .trim
  if pointsTo ``AeneasBorrowedText.borrowOwned then return some .asStr
  return none

private def reifyOptionalBranches {α : Type} (label : String) (discrType motive : Expr)
    (alternatives : Array Expr) (rest : Expr) (onPresent onAbsent : Expr → ExportM α) :
    ExportM (α × α) := do
  let .lam _ _ target .default := motive
    | throwError "expected explicit {label} motive"
  unless !target.hasLooseBVar 0 && alternatives.size == 2 do
    throwError "expected nondependent exhaustive {label} matcher"
  let payloadType := discrType.getAppArgs[0]!
  let nonePattern := mkApp (mkConst ``Option.none [.zero]) payloadType
  let somePattern := mkApp2 (mkConst ``Option.some [.zero]) payloadType (.bvar 0)
  let mut rest := rest
  let mut present : Option α := none
  let mut absent : Option α := none
  for i in [:alternatives.size] do
    let .forallE _ altType next _ := rest | throwError "missing {label} alternative type"
    let .forallE _ binderType patternType .default := altType
      | throwError "expected {label} alternative binder"
    let .lam _ actualType body .default := alternatives[i]!
      | throwError "expected explicit {label} alternative"
    unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
        patternType.getAppNumArgs == 1 do
      throwError "unsupported dependent {label} alternative"
    let pattern := patternType.getAppArgs[0]!
    if pattern == somePattern then
      unless present.isNone && (← isDefEq binderType payloadType) do
        throwError "invalid {label} Some alternative"
      present := some (← onPresent body)
    else if pattern == nonePattern then
      unless absent.isNone && binderType == mkConst ``Unit do
        throwError "invalid {label} None alternative"
      absent := some (← onAbsent body)
    else throwError "unknown {label} constructor pattern"
    rest := next
  let (some someBranch, some noneBranch) := (present, absent)
    | throwError "expected both {label} alternatives"
  return (someBranch, noneBranch)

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
        if (← getRecords)[id]!.erased then return .record id []
    return value.1
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    let value ← expression ctx (fuel-1) value (some ty)
    unless isPlace value do throwError "expression let requires an immutable place"
    return ← expression (some (value,ty) :: ctx) (fuel-1) body expected
  if let .const constructor [] := e then
    if let .ctorInfo info ← getConstInfo constructor then
      if let .enumeration id ← scalar (mkConst info.induct) then
        let some (_,tag) := (← getEnums)[id]!.constructors.find? (·.1 == constructor)
          | throwError "unknown functional enum constructor identity"
        if let some ty := expected then
          unless ty == .enumeration id do throwError "functional enum nominal mismatch"
        if bound : tag < 4294967296 then return .enumLiteral id ⟨tag,bound⟩
        else throwError "functional enum tag out of range"
  -- Treat the generated direct observer as a candidate and check its exact
  -- meaning against the instance that provided the constructor tags.
  -- The generic observer `@read_discriminant E U32 inst x` that newer Aeneas
  -- prints, where `inst` is the instance the enum was admitted with.
  if (← read).payloadEnums && head e ``Aeneas.Std.Discriminant.read_discriminant 4 then
    let args := e.getAppArgs
    let .enumeration id ← scalar args[0]! | throwError "functional enum observer requires a checked fieldless enum"
    let info := (← getEnums)[id]!
    unless args[1]! == mkConst ``Aeneas.Std.U32 && args[2]!.consumeMData == mkConst info.observer do
      throwError "functional enum observer identity mismatch"
    let operand ← expression ctx (fuel-1) args[3]! (some (.enumeration id))
    unless (← operandType ctx operand) == .enumeration id && expected.all (· == .u32) do
      throwError "functional enum discriminant operand or result type mismatch"
    return .enumTag id operand
  if let .const observer [] := e.getAppFn then
    if e.getAppNumArgs == 1 && observer == .str observer.getPrefix "read_discriminant" then
      let .forallE _ domain range .default := (← getConstInfo observer).type
        | throwError "functional enum observer requires a unary monomorphic signature"
      unless domain == mkConst observer.getPrefix && (← isDefEq range (mkConst ``Aeneas.Std.U32)) do
        throwError "functional enum observer requires its nominal U32 signature"
      let .enumeration id ← scalar domain
        | throwError "functional enum observer requires a checked fieldless enum"
      let info := (← getEnums)[id]!
      let same ← withLocalDeclD `item domain fun item => do
        let exact := mkAppN (mkConst ``Aeneas.Std.Discriminant.read_discriminant [.zero,.zero])
          #[domain, mkConst ``Aeneas.Std.U32, mkConst info.observer, item]
        withTransparency .all (isDefEq (mkApp (mkConst observer) item) exact)
      unless same do throwError "functional enum observer identity mismatch"
      let operand ← expression ctx (fuel-1) e.getAppArgs[0]! (some (.enumeration id))
      unless (← operandType ctx operand) == .enumeration id && expected.all (· == .u32) do
        throwError "functional enum discriminant operand or result type mismatch"
      return .enumTag id operand
  if (← read).privateStrLiterals && head e ``Aeneas.Std.toStr 2 then
    let args := e.getAppArgs
    let .lit (.strVal text) := args[0]! | throwError "expected a closed borrowed string literal"
    unless expected.all (· == .str) do throwError "borrowed string literal type mismatch"
    let sourceBound := args[1]!
    let .forallE _ _ (.forallE _ boundType _ _) _ := (← getConstInfo ``Aeneas.Std.toStr).type
      | throwError "expected exact Aeneas toStr signature"
    unless !sourceBound.hasLooseBVars && !sourceBound.hasFVar &&
        (← isDefEq (← inferType sourceBound) (boundType.instantiate1 args[0]!)) do
      throwError "expected a closed source UTF-8 width proof"
    if bound : text.toByteArray.size ≤ Aeneas.Std.U32.max then
      return .strLiteral text bound
    else
      throwError "borrowed string literal exceeds U32 byte width"
  if head e ``Aeneas.Std.alloc.vec.Vec.new 1 then
    let .vector element ← scalar (← inferType e)
      | throwError "expected typed Vec::new result"
    if let some ty := expected then
      unless ty == .vector element do throwError "Vec::new element type mismatch"
    return .vectorEmpty element
  if e == mkConst ``Unit.unit then
    if let some (.record id) := expected then
      if (← getRecords)[id]!.erased then return .record id []
    return .unit
  if e == mkConst ``Bool.true then return .boolean true
  if e == mkConst ``Bool.false then return .boolean false
  if (← read).resultInputs && head e ``Aeneas.Std.I32.ofInt 2 then
    let raw := e.getAppArgs[0]!
    let some n ← Lean.Meta.getIntValue? raw | throwError "expected i32 literal"
    unless expected.all (· == .i32) && (← isDefEq raw (Lean.toExpr n)) do
      throwError "unexpected i32 literal type or instance"
    if h : -2147483648 ≤ n ∧ n < 2147483648 then return .signedLiteral n h
    else throwError "i32 literal out of range"
  if head e ``Aeneas.Std.U8.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u8 literal"
    if h : n < 256 then return .byteLiteral ⟨n,h⟩ else throwError "u8 literal out of range"
  if head e ``Aeneas.Std.U64.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u64 literal"
    if h : n < 18446744073709551616 then return .longLiteral ⟨n,h⟩ else throwError "u64 literal out of range"
  if (← read).privateVectorLength && head e ``Aeneas.Std.alloc.vec.Vec.len 2 then
    let args := e.getAppArgs
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) args[0]!)
    let .vector element := vectorType | throwError "expected typed Vec::len input"
    let vector ← expression ctx (fuel-1) args[1]! (some vectorType)
    unless (← operandType ctx vector) == vectorType && expected.all (· == .usize) do
      throwError "functional Vec::len operand or result type mismatch"
    return .vectorLength element vector
  if head e ``Aeneas.Std.Slice.len 2 then
    unless (← scalar e.getAppArgs[0]!) == .u8 do throwError "expected Slice U8 length element"
    let slice ← expression ctx (fuel-1) e.getAppArgs[1]! (some .bytes)
    unless (← operandType ctx slice) == .bytes do throwError "expected Slice U8 length operand"
    return .byteSliceLength slice
  if (← read).signedCasts && head e ``Aeneas.Std.IScalar.hcast 3 then
    let args := e.getAppArgs
    unless args[0]! == mkConst ``Aeneas.Std.IScalarTy.I32 &&
        args[1]! == mkConst ``Aeneas.Std.UScalarTy.U32 do
      throwError "expected a signed i32 to u32 cast"
    let value ← expression ctx (fuel-1) args[2]! (some .i32)
    unless (← operandType ctx value) == .i32 do throwError "expected an i32 operand"
    return .cast .u32 value
  if head e ``Aeneas.Std.UScalar.cast 3 then
    let args := e.getAppArgs
    unless args[0]! == mkConst ``Aeneas.Std.UScalarTy.U8 || args[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 do
      throwError "unsupported fixed unsigned cast source"
    let target ← if args[1]! == mkConst ``Aeneas.Std.UScalarTy.U8 then pure Scalar.u8
      else if args[1]! == mkConst ``Aeneas.Std.UScalarTy.U32 then pure Scalar.u32
      else if args[1]! == mkConst ``Aeneas.Std.UScalarTy.Usize then do
        unless args[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 && (← read).sourceTarget.isSome do
          throwError "usize cast requires source provenance and u32 input"
        pure Scalar.usize
      else throwError "unsupported fixed unsigned cast target"
    return .cast target (← expression ctx (fuel-1) args[2]!)
  if head e ``Aeneas.Std.U32.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u32 literal"
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 literal out of range"
  let a := e.getAppArgs
  if (← read).privateEnumResult &&
      (head e ``Aeneas.Std.core.result.Result.Ok 3 || head e ``Aeneas.Std.core.result.Result.Err 3) then
    let resultType := mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) a[0]! a[1]!
    let .enumResult id ← scalar resultType
      | throwError "expected checked enum result constructor"
    unless expected.all (· == .enumResult id) do throwError "functional enum result constructor type mismatch"
    if head e ``Aeneas.Std.core.result.Result.Err 3 then
      unless a[2]!.consumeMData == mkConst ``Unit.unit do
        throwError "functional enum result requires the exact Unit error constructor"
      return .enumResultErr id
    let value ← expression ctx (fuel-1) a[2]! (some (.enumeration id))
    unless (← operandType ctx value) == .enumeration id do
      throwError "functional enum result success type mismatch"
    return .enumResultOk id value
  if head e ``Aeneas.Std.core.result.Result.Ok 3 || head e ``Aeneas.Std.core.result.Result.Err 3 then
    let .result okTy errTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) a[0]! a[1]!)
      | throwError "unsupported functional Result constructor"
    unless expected.all (· == .result okTy errTy) do throwError "result expression type mismatch"
    if head e ``Aeneas.Std.core.result.Result.Ok 3 then
      let value ← expression ctx (fuel-1) a[2]! (some okTy)
      unless (← operandType ctx value) == okTy do throwError "result Ok payload type mismatch"
      return .resultOk errTy value
    let value ← expression ctx (fuel-1) a[2]! (some errTy)
    unless (← operandType ctx value) == errTy do throwError "result Err payload type mismatch"
    return .resultErr okTy value
  if head e ``Option.none 1 || head e ``Option.some 2 then
    let optionType ← scalar (mkApp (mkConst ``Option [.zero]) a[0]!)
    match optionType with
    | .optionalU32 =>
      unless expected.all (· == .optionalU32) do throwError "functional optional u32 constructor type mismatch"
      if head e ``Option.none 1 then return .optionalU32None
      let payload ← expression ctx (fuel-1) a[1]! (some .u32)
      unless (← operandType ctx payload) == .u32 do throwError "functional optional u32 payload type mismatch"
      return .optionalU32Some payload
    | .optionalRecord id =>
      unless expected.all (· == .optionalRecord id) do
        throwError "functional optional record constructor type mismatch"
      if head e ``Option.none 1 then return .optionalRecordNone id
      let payload ← expression ctx (fuel-1) a[1]! (some (.record id))
      unless (← operandType ctx payload) == .record id do
        throwError "functional optional record payload type mismatch"
      let fields ← checkedOptionalShapes id
      return .optionalRecordSome id fields payload
    | .option payload =>
      unless expected.all (· == .option payload) do throwError "option expression type mismatch"
      if head e ``Option.none 1 then return .none payload
      let value ← expression ctx (fuel-1) a[1]! (some payload)
      unless (← operandType ctx value) == payload do throwError "option payload type mismatch"
      return .some value
    | _ => throwError "unsupported functional Option constructor"
  if head e ``Bool.not 1 then return .not (← expression ctx (fuel-1) a[0]!)
  if head e ``HAnd.hAnd 6 || head e ``HOr.hOr 6 || head e ``HXor.hXor 6 then
    let u32 := mkConst ``Aeneas.Std.U32
    unless (← isDefEq a[0]! u32) && (← isDefEq a[1]! u32) && (← isDefEq a[2]! u32) do
      throwError "bitwise operators are currently limited to u32"
    unless expected.all (· == .u32) do throwError "bitwise result type mismatch"
    let op := if head e ``HAnd.hAnd 6 then WordOp.and else if head e ``HOr.hOr 6 then WordOp.or else WordOp.xor
    -- The operator's meaning is not trusted here: source_eq proves it in the kernel.
    let left ← expression ctx (fuel-1) a[4]! (some .u32)
    let right ← expression ctx (fuel-1) a[5]! (some .u32)
    unless (← operandType ctx left) == .u32 && (← operandType ctx right) == .u32 do
      throwError "bitwise operand type mismatch"
    return .word op left right
  if head e ``Aeneas.Std.core.num.U32.wrapping_add 2 || head e ``Aeneas.Std.core.num.U32.wrapping_sub 2 ||
      head e ``Aeneas.Std.core.num.U32.wrapping_shl 2 || head e ``Aeneas.Std.core.num.U32.wrapping_shr 2 then
    unless expected.all (· == .u32) do throwError "wrapping result type mismatch"
    let left ← expression ctx (fuel-1) a[0]! (some .u32)
    let right ← expression ctx (fuel-1) a[1]! (some .u32)
    unless (← operandType ctx left) == .u32 && (← operandType ctx right) == .u32 do
      throwError "wrapping operand type mismatch"
    let op := if head e ``Aeneas.Std.core.num.U32.wrapping_add 2 then WrapOp.add
      else if head e ``Aeneas.Std.core.num.U32.wrapping_sub 2 then .sub
      else if head e ``Aeneas.Std.core.num.U32.wrapping_shl 2 then .shl else .shr
    return .wrap op left right
  if head e ``Complement.complement 3 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) do throwError "bitwise not is currently limited to u32"
    unless expected.all (· == .u32) do throwError "bitwise not result type mismatch"
    let value ← expression ctx (fuel-1) a[2]! (some .u32)
    unless (← operandType ctx value) == .u32 do throwError "bitwise not operand type mismatch"
    return .complement value
  if head e ``BEq.beq 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .equal left right
  if head e ``bne 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .different left right
  if head e ``Decidable.decide 2 then return ← proposition ctx (fuel-1) a[0]!
  if head e ``Prod.mk 4 then
    let .record id ← scalar (mkApp2 (mkConst ``Prod [.zero,.zero]) a[0]! a[1]!)
      | throwError "expected product constructor type"
    let fields := (← getRecords)[id]!.fields
    return .record id [← expression ctx (fuel-1) a[2]! (some fields[0]!.ty),
      ← expression ctx (fuel-1) a[3]! (some fields[1]!.ty)]
  if head e ``Prod.fst 3 || head e ``Prod.snd 3 then
    let .record id ← scalar (mkApp2 (mkConst ``Prod [.zero,.zero]) a[0]! a[1]!)
      | throwError "expected product projection type"
    return .field id (if head e ``Prod.fst 3 then 0 else 1)
      (← expression ctx (fuel-1) a[2]! (some (.record id)))
  if let .proj structureName index base := e then
    if structureName == ``Prod then
      let operand ← expression ctx (fuel-1) base
      let .record id ← operandType ctx operand | throwError "expected product place"
      let layout := (← getRecords)[id]!
      unless layout.product && index < 2 do throwError "invalid product projection"
      return .field id index operand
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
      let layout := (← getRecords)[id]!
      unless layout.variants.isEmpty do
        let some tag := layout.variants.findIdx? (·.1 == declName) | throwError "unknown payload enum constructor"
        let slots := layout.variants[tag]!.2
        unless slots.size == a.size do throwError "payload enum constructor field count"
        let mut values := #[]
        for index in [:layout.fields.size] do
          if index == 0 then
            if bound : tag < 4294967296 then values := values.push (.literal ⟨tag, bound⟩)
            else throwError "payload enum tag out of range"
          else match slots.idxOf? index with
            | some k => values := values.push (← expression ctx (fuel-1) a[k]! (some layout.fields[index]!.ty))
            | none => values := values.push (← payloadSlotDefault layout.fields[index]!.ty)
        return .record id values.toList
      return .record id (← a.toList.zipIdx.mapM (fun (arg,index) => expression ctx (fuel-1) arg (some layout.fields[index]!.ty)))
    if a.isEmpty then
      if let some value ← literalConst? declName then return ← expression ctx (fuel-1) value expected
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
    refuseCollectionComparison ctx left right
    return if head e ``Eq 3 then .equal left right else .different left right
  if head e ``LT.lt 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .lt left right
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .gt left right
    return .greater left right
  if head e ``LE.le 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .le left right
    return .lessEqual left right
  if head e ``GE.ge 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .ge left right
    return .greaterEqual left right
  throwError "unsupported scalar proposition: {e}"
end
private def condition (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) : ExportM Condition := do
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return .atom (← expression ctx fuel a[1]!)
  if head e ``LT.lt 4 then
    let left ← expression ctx fuel a[2]!
    let right ← expression ctx fuel a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .atom (.longCmp .lt left right)
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx fuel a[2]!
    let right ← expression ctx fuel a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .atom (.longCmp .gt left right)
    return .greater left right
  return .atom (← proposition ctx fuel e)
-- Aeneas may combine conditional assertions into pure Boolean formulas. Keep
-- those formulas as control flow: no new scalar operation or eager effectful
-- evaluation is introduced. Atomic predicates keep their existing encoding.
private partial def compoundPredicate (e : Expr) (fuel := 64) : Bool :=
  if fuel == 0 then false else
  let e := e.consumeMData
  if head e ``Or 2 || head e ``And 2 || head e ``Bool.or 2 || head e ``Bool.and 2 then true
  else if head e ``Not 1 || head e ``Bool.not 1 || head e ``Decidable.decide 2 then
    compoundPredicate e.getAppArgs[0]! (fuel-1)
  else if head e ``Eq 3 && e.getAppArgs[0]! == mkConst ``Bool &&
      e.getAppArgs[2]! == mkConst ``Bool.true then compoundPredicate e.getAppArgs[1]! (fuel-1)
  else false
private partial def branchPredicate {α : Type} (branch : Condition → α → α → α)
    (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) (yes no : α)
    (assertion := false) (boolean := false) : ExportM α := do
  if fuel == 0 then throwError "functional predicate depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if !compoundPredicate e fuel then
    let leaf ← if boolean then pure (.atom (← expression ctx fuel e))
      else if assertion then pure (.atom (← proposition ctx fuel e))
      else condition ctx fuel e
    return branch leaf yes no
  if (boolean && head e ``Bool.or 2) || (!boolean && head e ``Or 2) then
    let rest ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion boolean
    return ← branchPredicate branch ctx (fuel-1) a[0]! yes rest assertion boolean
  if (boolean && head e ``Bool.and 2) || (!boolean && head e ``And 2) then
    let rest ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion boolean
    return ← branchPredicate branch ctx (fuel-1) a[0]! rest no assertion boolean
  if (boolean && head e ``Bool.not 1) || (!boolean && head e ``Not 1) then
    return ← branchPredicate branch ctx (fuel-1) a[0]! no yes assertion boolean
  if boolean && head e ``Decidable.decide 2 then
    return ← branchPredicate branch ctx (fuel-1) a[0]! yes no assertion false
  if !boolean && head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion true
  throwError "unsupported compound functional predicate: {e}"

private def recordInlined (declName : Name) : ExportM Unit :=
  modify fun state => if state.inlined.contains declName then state
    else {state with inlined := state.inlined ++ [declName]}

private def ownedBySource (declName : Name) : ExportM Bool := do
  let env ← getEnv
  let some owner := env.getModuleIdxFor? declName | return false
  return env.header.moduleNames[owner.toNat]? == some (← read).sourceModule

/-- Reads of a field of a record literal, left by inlining a call that was
given that literal, become the field's value (`{side := x}.side` is `x`). -/
private def reduceRecordProjections (env : Environment) (e : Expr) : Expr :=
  e.replace fun sub =>
    let field := fun (structName : Name) (index : Nat) (value : Expr) =>
      if isStructure env structName then
        let ctor := getStructureCtor env structName
        if value.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then
          value.getAppArgs[ctor.numParams + index]?
        else none
      else none
    if let .proj structName index value := sub then field structName index value
    else if let .const projName _ := sub.getAppFn then
      if let some info := env.getProjectionFnInfo? projName then
        if info.fromClass || sub.getAppNumArgs != info.numParams + 1 then none
        else if let some (.ctorInfo c) := env.find? info.ctorName then
          field c.induct info.i sub.getAppArgs[info.numParams]!
        else none
      else none
    else none

/-- Untrusted monomorphisation step. A call to a generic source function (one
with universe or non-explicit parameters, i.e. type and trait-instance
arguments) is replaced by its body at the call's arguments, and a trait method
read from a closed source trait instance is replaced by that instance's field.
The source proof unfolds the same definitions, so the kernel checks that the
inlined tree computes exactly the generic Rust call. Recursive generic
functions are refused: their bodies cannot be inlined. With
`--inline-record-calls`, a monomorphic source call given a record literal is
inlined the same way. -/
private def monomorphiseStep (e : Expr) : ExportM (Option Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let fieldOf (structName : Name) (index : Nat) (inst : Expr) (rest : Array Expr) : ExportM (Option Expr) := do
    if inst.hasLooseBVars || inst.hasFVar || inst.hasMVar then return none
    unless ← ownedBySource structName do return none
    let .const instName _ := inst.getAppFn | return none
    unless ← ownedBySource instName do return none
    let value ← withTransparency .all (whnf inst)
    unless isStructure (← getEnv) structName do return none
    let ctor := getStructureCtor (← getEnv) structName
    unless value.isAppOf ctor.name do throwError "trait instance did not reduce to its constructor: {instName}"
    let some field := value.getAppArgs[ctor.numParams + index]? | throwError "trait instance field out of range"
    recordInlined instName
    return some (mkAppN field rest).headBeta
  if let .proj structName index inst := fn then
    return ← fieldOf structName index inst args
  let .const callee _ := fn | return none
  -- The linked vector operation lives in the source module and has a
  -- type parameter. Keep the call intact so reify checks its definition,
  -- allocator, receiver and index before interpreting the operation.
  if (← read).frontRemove == some callee then return none
  let env ← getEnv
  if let some projection := env.getProjectionFnInfo? callee then
    if projection.fromClass || args.size <= projection.numParams then return none
    let .ctorInfo ctor ← getConstInfo projection.ctorName | return none
    return ← fieldOf ctor.induct projection.i args[projection.numParams]! (args.extract (projection.numParams+1) args.size)
  unless ← ownedBySource callee do return none
  -- Matchers carry implicit motives but are handled (and proved) as matches.
  if (← isMatcher callee) || callee.isInternalDetail then return none
  let info ← getConstInfo callee
  let rec explicitOnly : Expr → Bool
    | .forallE _ _ rest .default => explicitOnly rest
    | .forallE .. => false
    | _ => true
  let env ← getEnv
  let recordLiteral := fun (arg : Expr) => match arg.getAppFn with
    | .const ctor _ => (env.find? ctor).any (fun | .ctorInfo c => isStructure env c.induct | _ => false)
    | _ => false
  let byRecord := (← read).inlineRecordCalls && args.any recordLiteral
  if info.levelParams.isEmpty && explicitOnly info.type && !byRecord then return none
  let .defnInfo definition := info | throwError "generic source function has no definition: {callee}"
  if definition.value.getUsedConstants.contains callee then
    throwError "recursive generic source function cannot be monomorphised: {callee}"
  if args.any (fun arg => arg.hasFVar || arg.hasMVar) then return none
  let some unfolded ← withTransparency .all (unfoldDefinition? e) | throwError "generic source function did not unfold: {callee}"
  recordInlined callee
  return some (reduceRecordProjections env unfolded.headBeta)

/-- `bind (bind v k') k` becomes `bind v (fun y => bind (k' y) k)`, so an
inlined generic body that is itself a bind chain reads as one flat chain. The
source proof rewrites with `Aeneas.Std.bind_assoc`. -/
private def reassociateBind (outer inner : Expr) : Option Expr :=
  let outerArgs := outer.getAppArgs
  let innerArgs := inner.getAppArgs
  let outerResult := if head outer ``Bind.bind 6 then outerArgs[3]! else outerArgs[1]!
  let (innerAlpha, innerCont, innerResultIndex, innerContIndex) :=
    if head inner ``Bind.bind 6 then (innerArgs[2]!, innerArgs[5]!, 3, 5) else (innerArgs[0]!, innerArgs[3]!, 1, 3)
  let rebuiltOuter := fun (value : Expr) =>
    let lifted := outerArgs.map (·.liftLooseBVars 0 1)
    let valueIndex := if head outer ``Bind.bind 6 then 4 else 2
    mkAppN outer.getAppFn (lifted.set! valueIndex value)
  let body := rebuiltOuter (mkApp (innerCont.liftLooseBVars 0 1) (.bvar 0)).headBeta
  some (mkAppN inner.getAppFn ((innerArgs.set! innerResultIndex outerResult).set! innerContIndex
    (.lam `y innerAlpha body .default)))

/-- `Result::unwrap`/`expect` (a match whose Err arm panics) and `unwrap_or` (a
match whose Err arm returns the default), with the Ok payload as local `locals`. -/
private def resultUnwrapSubject? (e : Expr) : Option (Expr × Expr × Expr) :=
  let a := e.getAppArgs
  if head e ``Aeneas.Std.core.result.Result.unwrap 4 then some (a[0]!, a[1]!, a[3]!)
  else if head e ``Aeneas.Std.core.result.Result.expect 5 then some (a[0]!, a[1]!, a[3]!)
  else none

private partial def reify (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) (returning := false) (calls := false) (expected : Option Scalar := none) : ExportM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Aeneas.Std.Array.index_usize 4 then
    unless (← read).sourceTarget.isSome && expected == some .u32 &&
        (← scalar a[0]!) == .u32 && head a[2]! ``Aeneas.Std.Array.make 4 do
      throwError "expected a private fixed u32 array and a bound target"
    let init := a[2]!.getAppArgs
    unless (← scalar init[0]!) == .u32 && (← isDefEq a[1]! init[1]!) &&
        head init[1]! ``Aeneas.Std.Usize.ofNat 2 do
      throwError "expected a fixed u32 array with literal extent"
    let size := init[1]!.getAppArgs[0]!
    let size := if head size ``OfNat.ofNat 3 then size.getAppArgs[1]! else size
    let .lit (.natVal count) := size | throwError "nonliteral array extent"
    unless 0 < count && count ≤ 256 do throwError "fixed u32 array length outside 1..256"
    let mut rest := init[2]!.consumeMData
    let mut values := #[]
    for _ in [:count] do
      unless head rest ``List.cons 3 do throwError "expected a full literal list for fixed array"
      let args := rest.getAppArgs
      let value ← expression ctx (fuel-1) args[1]! (some .u32)
      unless (← operandType ctx value) == .u32 do throwError "expected u32 array element"
      match value with
      | .param _ | .local _ | .literal _ => values := values.push value
      | _ => throwError "expected an existing u32 value or literal array element"
      rest := args[2]!.consumeMData
    unless head rest ``List.nil 1 do throwError "excess fixed array elements"
    let index ← expression ctx (fuel-1) a[3]! (some .usize)
    unless (← operandType ctx index) == .usize do throwError "expected a usize array index"
    modify (fun s => {s with usesWordArray := true})
    return .wordArrayGet values.toList index
  if head e ``Aeneas.Std.Slice.index_usize 3 then
    unless (← scalar a[0]!) == .u8 do throwError "expected Slice U8 index element"
    let slice ← expression ctx (fuel-1) a[1]! (some .bytes)
    let index ← expression ctx (fuel-1) a[2]! (some .usize)
    unless (← operandType ctx slice) == .bytes && (← operandType ctx index) == .usize do
      throwError "slice index operand type mismatch"
    return .byteSliceGet slice index
  if let some body := uncurryApplication e then
    return ← reify ctx locals (fuel-1) body returning calls expected
  if calls then
    if let some inlined ← monomorphiseStep e then
      return ← reify ctx locals (fuel-1) inlined returning calls expected
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value (some ty))) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body returning calls expected)
  if head e ``ite 5 then
    return ← branchPredicate Tree.branch ctx fuel a[1]!
      (← reify ctx locals (fuel-1) a[3]! returning calls expected)
      (← reify ctx locals (fuel-1) a[4]! returning calls expected)
  if let some matcher ← matchMatcherApp? e then
    let info ← getConstInfo matcher.matcherName
    if let .forallE _ _ (.forallE _ discrType _ _) _ := info.type then
      if head discrType ``Aeneas.Std.core.result.Result 2 && !(← read).privateEnumResult &&
          !(← read).resultInputs then
        let .result okTy errTy ← scalar discrType | throwError "expected result matcher subject"
        unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 && matcher.alts.size == 2 do
          throwError "unsupported result matcher shape"
        let subject ← expression ctx fuel matcher.discrs[0]! (some (.result okTy errTy))
        unless (← operandType ctx subject) == .result okTy errTy do throwError "result matcher subject type mismatch"
        let .forallE _ _ (.forallE _ _ rest _) _ := info.type | throwError "expected result matcher alternatives"
        let types := discrType.getAppArgs
        let mut rest := rest
        let mut okArm : Option Tree := none
        let mut errArm : Option Tree := none
        for i in [:2] do
          let .forallE _ altType next _ := rest | throwError "missing result matcher alternative type"
          let .forallE _ binderType patternType _ := altType | throwError "unsupported result matcher alternative"
          let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit result matcher alternative"
          unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
            throwError "unsupported dependent result pattern"
          let pattern := patternType.getAppArgs[0]!
          let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
          if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok && okArm.isNone then
            unless (← scalar binderType) == okTy do throwError "result Ok binder type mismatch"
            okArm := some (← reify (some (.local locals, okTy) :: ctx) (locals+1) (fuel-1) body returning calls expected)
          else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err && errArm.isNone then
            unless (← scalar binderType) == errTy do throwError "result Err binder type mismatch"
            errArm := some (← reify (some (.local locals, errTy) :: ctx) (locals+1) (fuel-1) body returning calls expected)
          else throwError "result matcher requires one Ok and one Err alternative"
          rest := next
        let (some okBranch, some errBranch) := (okArm, errArm)
          | throwError "result matcher requires one Ok and one Err alternative"
        return .matchResult subject okBranch errBranch
      if head discrType ``Option 1 then
        if let .option payload ← scalar discrType then
          unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 && matcher.alts.size == 2 do
            throwError "unsupported option matcher shape"
          let subject ← expression ctx fuel matcher.discrs[0]! (some (.option payload))
          unless (← operandType ctx subject) == .option payload do throwError "option matcher subject type mismatch"
          let .forallE _ _ (.forallE _ _ rest _) _ := info.type | throwError "expected option matcher alternatives"
          let mut rest := rest
          let mut noArm : Option Tree := none
          let mut someArm : Option Tree := none
          for i in [:2] do
            let .forallE _ altType next _ := rest | throwError "missing option matcher alternative type"
            let .forallE _ binderType patternType _ := altType | throwError "unsupported option matcher alternative"
            let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit option matcher alternative"
            unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
              throwError "unsupported dependent option pattern"
            let pattern := patternType.getAppArgs[0]!
            if head pattern ``Option.none 1 && noArm.isNone then
              unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk none alternative"
              noArm := some (← reify (none :: ctx) locals (fuel-1) body returning calls expected)
            else if head pattern ``Option.some 2 && pattern.getAppArgs[1]! == .bvar 0 && someArm.isNone then
              unless (← scalar binderType) == payload do throwError "option payload binder type mismatch"
              someArm := some (← reify (some (.local locals,payload) :: ctx) (locals+1) (fuel-1) body returning calls expected)
            else throwError "option matcher requires one none and one some alternative"
            rest := next
          let (some no, some yes) := (noArm, someArm) | throwError "option matcher requires one none and one some alternative"
          return .matchOption subject no yes
  if let some matcher ← matchMatcherApp? e then
    AeneasScalarMatcher.requireShape matcher.numParams matcher.numDiscrs matcher.remaining.size matcher.alts.size false
    let info ← getConstInfo matcher.matcherName
    let .forallE _ _ rest _ := info.type | throwError "expected matcher motive"
    let .forallE _ discrType rest _ := rest | throwError "expected matcher discriminant"
    if (← read).resultInputs && head discrType ``Aeneas.Std.core.result.Result 2 then
      let .result first second ← scalar discrType | throwError "expected checked scalar Result matcher"
      let .lam _ _ target .default := matcher.motive | throwError "expected explicit scalar Result motive"
      unless !target.hasLooseBVar 0 && matcher.alts.size == 2 do
        throwError "expected nondependent exhaustive scalar Result matcher"
      let subject ← expression ctx fuel matcher.discrs[0]! (some (.result first second))
      unless (← operandType ctx subject) == .result first second do
        throwError "scalar Result matcher subject type mismatch"
      let types := discrType.getAppArgs
      let mut rest := rest
      let mut ok : Option Tree := none
      let mut err : Option Tree := none
      for i in [:matcher.alts.size] do
        let .forallE _ altType next _ := rest | throwError "missing scalar Result alternative type"
        let .forallE _ binderType patternType .default := altType
          | throwError "expected scalar Result payload binder"
        let .lam _ actualType body .default := matcher.alts[i]!
          | throwError "expected explicit scalar Result alternative"
        unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
            patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent scalar Result alternative"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok then
          unless ok.isNone && (← isDefEq binderType types[0]!) do throwError "invalid scalar Result Ok alternative"
          ok := some (← reify (some (.local locals, first) :: ctx)
            (locals+1) (fuel-1) body returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err then
          unless err.isNone && (← isDefEq binderType types[1]!) do throwError "invalid scalar Result Err alternative"
          err := some (← reify (some (.local locals, second) :: ctx) (locals+1) (fuel-1) body returning calls expected)
        else throwError "unknown scalar Result constructor pattern"
        rest := next
      let (some okBranch, some errBranch) := (ok, err) | throwError "expected both scalar Result alternatives"
      return .matchResult subject okBranch errBranch
    if (← read).privateEnumResult && head discrType ``Aeneas.Std.core.result.Result 2 then
      let .enumResult id ← scalar discrType | throwError "expected checked enum Result matcher"
      let .lam _ _ target .default := matcher.motive | throwError "expected explicit enum Result motive"
      unless !target.hasLooseBVar 0 && matcher.alts.size == 2 do
        throwError "expected nondependent exhaustive enum Result matcher"
      let subject ← expression ctx fuel matcher.discrs[0]! (some (.enumResult id))
      unless (← operandType ctx subject) == .enumResult id do
        throwError "enum Result matcher subject type mismatch"
      let types := discrType.getAppArgs
      let mut rest := rest
      let mut ok : Option Tree := none
      let mut err : Option Tree := none
      for i in [:matcher.alts.size] do
        let .forallE _ altType next _ := rest | throwError "missing enum Result alternative type"
        let .forallE _ binderType patternType .default := altType
          | throwError "expected enum Result payload binder"
        let .lam _ actualType body .default := matcher.alts[i]!
          | throwError "expected explicit enum Result alternative"
        unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
            patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent enum Result alternative"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok then
          unless ok.isNone && (← isDefEq binderType types[0]!) do throwError "invalid enum Result Ok alternative"
          ok := some (← reify (some (.local locals, .enumeration id) :: ctx)
            (locals+1) (fuel-1) body returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err then
          unless err.isNone && binderType == mkConst ``Unit do throwError "invalid enum Result Err alternative"
          err := some (← reify (some (.unit, .unit) :: ctx) locals (fuel-1) body returning calls expected)
        else throwError "unknown enum Result constructor pattern"
        rest := next
      let (some okBranch, some errBranch) := (ok, err) | throwError "expected both enum Result alternatives"
      return .matchEnumResult id ((← getEnums)[id]!.constructors.toList.map Prod.snd) subject okBranch errBranch
    if ((← read).privateOptionalRecord || (← read).privateOptionalU32Match) && head discrType ``Option 1 then
      let optionType ← scalar discrType
      let armPlan : Option (Scalar × (ScalarExpr → Tree → Tree → Tree)) ← match optionType with
        | .optionalU32 =>
          pure (if (← read).privateOptionalU32Match then some (.u32, Tree.matchOptionalU32) else none)
        | .optionalRecord id => do
          let fields ← checkedOptionalShapes id
          pure (some (.record id, Tree.matchOptionalRecord id fields))
        | _ => pure none
      if let some (payload, dispatch) := armPlan then
        let label := if optionType == .optionalU32 then "optional u32" else "optional record"
        let subject ← expression ctx fuel matcher.discrs[0]! (some optionType)
        unless (← operandType ctx subject) == optionType do
          throwError "{label} matcher subject type mismatch"
        let (someBranch, noneBranch) ← reifyOptionalBranches label discrType matcher.motive matcher.alts rest
          (fun body => reify (some (.local locals, payload) :: ctx) (locals+1) (fuel-1)
            body returning calls expected)
          (fun body => reify (none :: ctx) locals (fuel-1) body returning calls expected)
        return dispatch subject someBranch noneBranch
    if let .const discrName [] := discrType then
      if (← read).payloadEnums && (getStructureInfo? (← getEnv) discrName).isNone &&
          (← getConstInfo discrName) matches .inductInfo _ then
        if let .record id ← scalar discrType then
          let layout := (← getRecords)[id]!
          unless layout.variants.isEmpty do
            let .lam _ _ target .default := matcher.motive | throwError "expected explicit payload enum motive"
            unless !target.hasLooseBVar 0 && matcher.alts.size == layout.variants.size do
              throwError "expected nondependent exhaustive payload enum matcher"
            let subject ← expression ctx fuel matcher.discrs[0]! (some (.record id))
            unless isPlace subject && (← operandType ctx subject) == .record id do
              throwError "payload enum matcher subject must be a typed place"
            let mut rest := rest
            let mut arms : Array (Option Tree) := Array.replicate layout.variants.size none
            for i in [:matcher.alts.size] do
              let .forallE _ altType next _ := rest | throwError "missing payload enum alternative type"
              -- Peel the constructor field binders (or the unit thunk of a
              -- field-less constructor) from both the type and the arm.
              let mut altTy := altType
              let mut body := matcher.alts[i]!
              let mut binders : Array Expr := #[]
              while true do
                match altTy, body with
                | .forallE _ binderType patternType .default, .lam _ actualType inner .default =>
                  unless binderType == actualType do throwError "payload enum alternative binder mismatch"
                  binders := binders.push binderType
                  altTy := patternType
                  body := inner
                | _, _ => break
              let count := binders.size
              unless altTy.getAppFn == .bvar (i+1+count) && altTy.getAppNumArgs == 1 do
                throwError "unsupported dependent payload enum pattern"
              let pattern := altTy.getAppArgs[0]!
              let .const ctor [] := pattern.getAppFn | throwError "expected payload enum constructor pattern"
              let some tag := layout.variants.findIdx? (·.1 == ctor)
                | throwError "payload enum alternative constructor identity mismatch"
              unless arms[tag]!.isNone do throwError "duplicate payload enum alternative"
              let slots := layout.variants[tag]!.2
              let mut armCtx := ctx
              if slots.isEmpty then
                unless count == 1 && binders[0]! == mkConst ``Unit && pattern.getAppNumArgs == 0 do
                  throwError "expected unit thunk for field-less payload enum alternative"
                armCtx := none :: armCtx
              else
                unless count == slots.size && pattern.getAppNumArgs == count do
                  throwError "payload enum alternative field count mismatch"
                for j in [:count] do
                  unless pattern.getAppArgs[j]! == .bvar (count-1-j) do
                    throwError "unsupported nested payload enum pattern"
                  let slot := slots[j]!
                  let fieldTy := layout.fields[slot]!.ty
                  unless (← payloadFieldScalar binders[j]!) == fieldTy do
                    throwError "payload enum binder type mismatch"
                  armCtx := some (.field id slot subject, fieldTy) :: armCtx
              let branch ← reify armCtx locals (fuel-1) body returning calls expected
              arms := arms.set! tag (some branch)
              rest := next
            let mut tree : Option Tree := none
            for tag' in (List.range arms.size).reverse do
              let some arm := arms[tag']! | throwError "missing payload enum alternative"
              tree := match tree with
                | none => some arm
                | some others =>
                  if bound : tag' < 4294967296 then
                    some (.branch (.atom (.equal (.field id 0 subject) (.literal ⟨tag', bound⟩))) arm others)
                  else none
            let some chain := tree | throwError "payload enum tag out of range"
            return chain
    if (← read).privateEnumMatch then
      if let .enumeration id ← scalar discrType then
        let constructors := (← getEnums)[id]!.constructors
        let .lam _ _ target .default := matcher.motive | throwError "expected explicit fieldless enum motive"
        unless !target.hasLooseBVar 0 && matcher.alts.size == constructors.size do
          throwError "expected nondependent exhaustive fieldless enum matcher"
        let subject ← expression ctx fuel matcher.discrs[0]! (some (.enumeration id))
        unless (← operandType ctx subject) == .enumeration id do
          throwError "fieldless enum matcher subject type mismatch"
        let mut rest := rest
        let mut arms : Array (Option Tree) := Array.replicate constructors.size none
        for i in [:matcher.alts.size] do
          let .forallE _ altType next _ := rest | throwError "missing fieldless enum alternative type"
          let .forallE _ binderType patternType .default := altType
            | throwError "expected fieldless enum alternative thunk"
          let .lam _ actualType body .default := matcher.alts[i]!
            | throwError "expected explicit fieldless enum alternative"
          unless binderType == mkConst ``Unit && (← isDefEq actualType binderType) &&
              patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
            throwError "expected nondependent unit thunk for fieldless enum alternative"
          let .const ctor [] := patternType.getAppArgs[0]! | throwError "expected fieldless enum constructor pattern"
          let some slot := constructors.findIdx? (fun declared => declared.1 == ctor)
            | throwError "fieldless enum alternative constructor identity mismatch"
          unless arms[slot]!.isNone do throwError "duplicate fieldless enum alternative"
          -- Mask the implementation thunk. It carries no Rust value and
          -- allocates no local slot in any successor.
          let branch ← reify (none :: ctx) locals (fuel-1) body returning calls expected
          arms := arms.set! slot (some branch)
          rest := next
        let branches ← (constructors.toList.zip arms.toList).mapM fun ((_, tag), branch) =>
          match branch with
          | some body => pure (tag, body)
          | none => throwError "missing fieldless enum constructor alternative"
        return .matchEnum id subject branches
    let ty ← matcherScalar discrType
    let subject ← expression ctx fuel matcher.discrs[0]! (some ty)
    checkMatcherSubject ctx subject ty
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
        unless (← isDefEq binderType discrType) do throwError "expected scalar fallback binder"
        unless pattern == .bvar 0 do throwError "expected exhaustive scalar fallback"
        fallback := some (← reify (some (subject,ty) :: ctx) locals (fuel-1) body returning calls expected)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk literal alternative"
        cases := cases ++ [(← AeneasScalarMatcher.patternLiteral ty pattern, ← reify (none :: ctx) locals (fuel-1) body returning calls expected)]
      rest := next
    let some result := fallback | throwError "missing scalar fallback"
    return cases.foldr (fun (tag, arm) next => .branch (.atom (.equal subject tag)) arm next) result
  -- `Ord::min`/`max` on u32 return the left operand when it is not past the right one: the
  -- default emitter prints `(a <= b ? a : b)` and `(a >= b ? a : b)`.
  if returning && (head e ``Aeneas.Std.core.cmp.impls.OrdU32.min 2 || head e ``Aeneas.Std.core.cmp.impls.OrdU32.max 2) then
    let x ← expression ctx (fuel-1) a[0]! (some .u32)
    let y ← expression ctx (fuel-1) a[1]! (some .u32)
    let test := if head e ``Aeneas.Std.core.cmp.impls.OrdU32.min 2 then ScalarExpr.lessEqual x y else .greaterEqual x y
    return .branch (.atom test) (.ret x) (.ret y)
  -- `r.unwrap()` / `r.expect(..)` in tail position, and `Ok(r.unwrap_or(d))`.
  if let some (okT, errT, r) := resultUnwrapSubject? e then
    let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) okT errT)
    let subject ← expression ctx fuel r (some resTy)
    return .matchResult subject (.ret (.local locals)) .panic
  if head e ``Aeneas.Std.Result.ok 2 && head a[1]! ``Aeneas.Std.core.result.Result.unwrap_or 4 then
    let ua := a[1]!.getAppArgs
    let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) ua[0]! ua[1]!)
    let .result okTy _ := resTy | throwError "unsupported unwrap_or operand type"
    let subject ← expression ctx fuel ua[2]! (some resTy)
    let default ← expression (none :: ctx) fuel ua[3]! (some okTy)
    return .matchResult subject (.ret (.local locals)) (.ret default)
  if returning then return .ret (← expression ctx fuel e expected)
  -- `Ord::clamp` on u32 asserts `low <= high`, then picks `low`, `high` or the value.
  if head e ``Aeneas.Std.core.cmp.impls.OrdU32.clamp 3 then
    let v ← expression ctx (fuel-1) a[0]! (some .u32)
    let low ← expression ctx (fuel-1) a[1]! (some .u32)
    let high ← expression ctx (fuel-1) a[2]! (some .u32)
    return .branch (.greater low high) .assertFail
      (.branch (.less v low) (.ret low) (.branch (.greater v high) (.ret high) (.ret v)))
  if head e ``Aeneas.Std.lift 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  -- A function whose body is a single `assert!` returns unit or fails.
  if head e ``Aeneas.Std.massert 2 then
    unless expected.all (· == .unit) do throwError "assertion result type mismatch"
    return ← branchPredicate Tree.branch ctx fuel a[0]! (.ret .unit) .assertFail true
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    if calls then
      let mut inlinedValue := value.consumeMData
      let mut changed := false
      for _ in [:64] do
        let some next ← monomorphiseStep inlinedValue | break
        inlinedValue := next.consumeMData
        changed := true
      -- A nested bind comes from an inlined body: either this step's, or one
      -- left in a continuation by an earlier reassociation.
      if (changed || !(← get).inlined.isEmpty) && (head inlinedValue ``Bind.bind 6 || head inlinedValue ``Aeneas.Std.bind 4) then
        if let some flat := reassociateBind e inlinedValue then
          modify fun state => {state with reassociated := true}
          return ← reify ctx locals (fuel-1) flat returning calls expected
      -- An inlined body returning a value of a type the IR has no layout for
      -- (an instance of a generic struct) is substituted into the continuation,
      -- and reads of its fields reduce. The proof rewrites with bind_ok.
      if (changed || !(← get).inlined.isEmpty) && head inlinedValue ``Aeneas.Std.Result.ok 2 then
        let admitted ← try let _ ← scalar alpha; pure true catch _ => pure false
        unless admitted do
          let substituted := mkApp (continuationLambda alpha continuation) inlinedValue.getAppArgs[1]!
          modify fun state => {state with substitutedOk := true}
          return ← reify ctx locals (fuel-1) (reduceRecordProjections (← getEnv) substituted.headBeta)
            returning calls expected
    let .lam _ binderType body .default := continuationLambda alpha continuation | throwError "expected explicit scalar bind continuation"
    -- The `?` operator: `let cf ← branch r; match cf with | Continue v => A
    -- | Break residual => from_residual T (FromSame E) residual` is a match on
    -- `r` whose Err arm returns `Err(e)` unchanged.
    if head value ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch 3 then
      let va := value.getAppArgs
      let .result okTy errTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) va[0]! va[1]!)
        | throwError "unsupported ? operand type"
      let subject ← expression ctx fuel va[2]! (some (.result okTy errTy))
      unless (← operandType ctx subject) == .result okTy errTy do throwError "? operand type mismatch"
      -- The function's own result type: the Err arm returns Err(e) at that type.
      let some (.result outOk outErr) := expected | throwError "? requires a Result-returning body"
      unless outErr == errTy do throwError "? requires the same error type (From conversions are unsupported)"
      let some matcher ← matchMatcherApp? body | throwError "expected ? ControlFlow match"
      unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 &&
          matcher.alts.size == 2 && matcher.discrs[0]!.consumeMData == .bvar 0 do
        throwError "unsupported ? ControlFlow match shape"
      let info ← getConstInfo matcher.matcherName
      let .forallE _ _ (.forallE _ discrType rest _) _ := info.type | throwError "expected ? matcher alternatives"
      unless head discrType ``Aeneas.Std.core.ops.control_flow.ControlFlow 2 do
        throwError "expected ? ControlFlow subject"
      let cfArgs := discrType.getAppArgs
      let mut rest := rest
      let mut okArm : Option Tree := none
      let mut errArm : Option Tree := none
      for i in [:2] do
        let .forallE _ altType next _ := rest | throwError "missing ? alternative type"
        let .forallE _ _ patternType _ := altType | throwError "unsupported ? alternative"
        let .lam _ _ armBody .default := matcher.alts[i]! | throwError "expected explicit ? alternative"
        unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent ? pattern"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) cfArgs[0]! cfArgs[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Continue && okArm.isNone then
          -- The Continue payload is the Ok value; the ControlFlow binder itself is not a local.
          okArm := some (← reify (some (.local locals, okTy) :: none :: ctx) (locals+1) (fuel-1)
            armBody returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Break && errArm.isNone then
          let armBody := armBody.consumeMData
          unless head armBody ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual 5 do
            throwError "? Break arm must return from_residual"
          let ra := armBody.getAppArgs
          let sameFrom := mkApp (mkConst ``Aeneas.Std.core.convert.FromSame [.zero]) va[1]!
          unless ra[3]!.consumeMData == sameFrom && ra[4]!.consumeMData == .bvar 0 do
            throwError "? requires the reflexive From conversion"
          errArm := some (.ret (.resultErr outOk (.local locals)))
        else throwError "? match requires one Continue and one Break alternative"
        rest := next
      let (some okBranch, some errBranch) := (okArm, errArm) | throwError "? match requires both alternatives"
      return .matchResult subject okBranch errBranch
    -- `let x ← r.unwrap()` (or `expect`): the Ok arm runs the rest with the
    -- payload as `x`; the Err arm panics.
    if let some (okT, errT, r) := resultUnwrapSubject? value then
      let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) okT errT)
      let .result okTy _ := resTy | throwError "unsupported unwrap operand type"
      let subject ← expression ctx fuel r (some resTy)
      return .matchResult subject
        (← reify (some (.local locals, okTy) :: ctx) (locals+1) (fuel-1) body returning calls expected) .panic
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (← branchPredicate Tree.branch ctx fuel value.getAppArgs[0]! (.ret .unit) .assertFail true)
        (← reify (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body false calls expected)
    unless ← isDefEq alpha binderType do throwError "functional bind signature mismatch"
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false calls (some ty)) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body false calls expected)
  -- Checked `u8` `+ - * / %`.
  let byteOp? : Option ByteOp :=
    if head e ``HAdd.hAdd 6 then some .add else if head e ``HSub.hSub 6 then some .sub
    else if head e ``HMul.hMul 6 then some .mul else if head e ``HDiv.hDiv 6 then some .div
    else if head e ``HMod.hMod 6 then some .rem else none
  if let some op := byteOp? then
    if (← isDefEq a[0]! (mkConst ``Aeneas.Std.U8)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U8)) then
      let left ← expression ctx fuel a[4]! (some .u8)
      let right ← expression ctx fuel a[5]! (some .u8)
      unless (← operandType ctx left) == .u8 && (← operandType ctx right) == .u8 do
        throwError "checked u8 arithmetic operand type mismatch"
      return .byteArith op left right
  -- Checked `u64` `+ -`.
  if head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 then
    if (← isDefEq a[0]! (mkConst ``Aeneas.Std.U64)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U64)) then
      let left ← expression ctx fuel a[4]! (some .u64)
      let right ← expression ctx fuel a[5]! (some .u64)
      unless (← operandType ctx left) == .u64 && (← operandType ctx right) == .u64 do
        throwError "checked u64 arithmetic operand type mismatch"
      return .longArith (if head e ``HAdd.hAdd 6 then .add else .sub) left right
  if head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked arithmetic is currently limited to u32"
    let left ← expression ctx fuel a[4]!
    let right ← expression ctx fuel a[5]!
    return if head e ``HAdd.hAdd 6 then .add left right else .sub left right
  -- Checked `u32` division and remainder (a zero divisor fails).
  if head e ``HDiv.hDiv 6 || head e ``HMod.hMod 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked division is currently limited to u32"
    let left ← expression ctx fuel a[4]!
    let right ← expression ctx fuel a[5]!
    return if head e ``HDiv.hDiv 6 then .div left right else .rem left right
  -- Checked `u32` multiplication (overflow fails).
  if head e ``HMul.hMul 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked multiplication is currently limited to u32"
    return .mul (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  -- `x << y` and `x >> y` on `u32` by a `u32` count: they fail for a count of 32 or more.
  if head e ``HShiftLeft.hShiftLeft 6 || head e ``HShiftRight.hShiftRight 6 then
    unless ← isDefEq a[0]! (mkConst ``Aeneas.Std.U32) do
      throwError "shifts are currently limited to u32"
    let left ← expression ctx fuel a[4]!
    -- A count is a `u32`, or a non-negative `i32` literal (`x << 16` is `x <<< 16#i32`).
    let right ← if ← isDefEq a[1]! (mkConst ``Aeneas.Std.U32) then expression ctx fuel a[5]!
      else if (← isDefEq a[1]! (mkConst ``Aeneas.Std.I32)) && head a[5]! ``Aeneas.Std.I32.ofInt 2 then do
        let n := a[5]!.getAppArgs[0]!
        let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
        let .lit (.natVal n) := n | throwError "expected a non-negative i32 shift count literal"
        if h : n < 32 then pure (.literal ⟨n, by omega⟩) else throwError "i32 shift count literal out of range"
      else throwError "shifts are currently limited to a u32 count or an i32 literal"
    return .shift (if head e ``HShiftLeft.hShiftLeft 6 then .left else .right) left right
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  if (← read).privateVectorIndex && head e ``Aeneas.Std.alloc.vec.Vec.index 6 then
    let usize := mkConst ``Aeneas.Std.Usize
    let pinnedInstance := mkApp (mkConst ``Aeneas.Std.core.slice.index.SliceIndexUsizeSlice [.zero]) a[0]!
    unless (← isDefEq a[1]! usize) && (← isDefEq a[2]! a[0]!) && a[3]! == pinnedInstance do
      throwError "functional Vec::index requires the pinned usize slice index instance"
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
    let .vector element := vectorType | throwError "expected typed functional Vec::index"
    unless expected == some (elementScalar element) do throwError "functional Vec::index result type mismatch"
    let vector ← expression ctx fuel a[4]! (some vectorType)
    let index ← if (← read).liveIndex && head a[5]! ``Aeneas.Std.Usize.ofNat 2 then do
      let n := a[5]!.getAppArgs[0]!
      let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
      let .lit (.natVal value) := n | throwError "expected a constant vector index"
      if h : value < 4294967296 then
        pure (ScalarExpr.cast .usize (.literal ⟨value,h⟩))
      else throwError "constant vector index exceeds the u32 domain"
    else expression ctx fuel a[5]! (some .usize)
    unless (← operandType ctx vector) == vectorType && (← operandType ctx index) == .usize do
      throwError "functional Vec::index operand type mismatch"
    return .vectorIndex element vector index
  if let some remove := (← read).frontRemove then
    if head e remove 4 then
      -- Only the exact linked external definition can interpret this application.
      let .defnInfo linked ← getConstInfo remove
        | throwError "expected linked Vec::remove definition"
      let .lam _ _ (.lam _ _ model .default) .implicit := linked.value.consumeMData
        | throwError "unexpected Vec::remove binders"
      unless head model.consumeMData ``AeneasVectorRemove.removeOwned 1 &&
          model.consumeMData.getAppArgs[0]! == .bvar 1 &&
          a[1]! == mkConst ``Aeneas.Std.alloc.alloc.Global do
        throwError "unexpected Vec::remove linkage"
      unless head a[3]! ``Aeneas.Std.Usize.ofNat 2 do throwError "expected a literal usize removal"
      let index := a[3]!.getAppArgs[0]!
      let index := if head index ``OfNat.ofNat 3 then index.getAppArgs[1]! else index
      let .lit (.natVal 0) := index | throwError "expected remove at zero"
      let ty ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
      let .vector item := ty | throwError "expected Vec::remove input"
      let some (.record id) := expected | throwError "expected Vec::remove product"
      let some product := (← getRecords)[id]? | throwError "missing Vec::remove product"
      unless product.product && product.fields.toList.map (·.ty) == [elementScalar item, ty] do
        throwError "unexpected Vec::remove result"
      let v ← expression ctx fuel a[2]! (some ty)
      unless (← operandType ctx v) == ty do throwError "unexpected Vec::remove receiver"
      return .vectorRemoveFront item id v
  if (← read).vectorAppend && head e ``Aeneas.Std.alloc.vec.Vec.push 3 then
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
    let .vector element := vectorType | throwError "expected typed functional Vec::push"
    unless expected == some vectorType do throwError "functional Vec::push result type mismatch"
    let vector ← expression ctx fuel a[1]! (some vectorType)
    let value ← expression ctx fuel a[2]! (some (elementScalar element))
    unless (← operandType ctx vector) == vectorType && (← operandType ctx value) == elementScalar element do
      throwError "functional Vec::push operand type mismatch"
    return .vectorAppend element vector value
  if (← read).borrowedText && a.size == 1 then
    if let .const callee [] := e.getAppFn then
      if let some op ← borrowedTextCall callee then
        let operand ← expression ctx fuel a[0]! (some op.input)
        unless (← operandType ctx operand) == op.input && expected == some op.result do
          throwError "functional borrowed text operation type mismatch"
        return .text op operand
  if calls then
    let .const callee [] := e.getAppFn | do
      if (← read).borrowedText || (← read).privateVectorLength then
        if let .const called _ := e.getAppFn then
          throwError "expected monomorphic direct functional call: {called}"
      throwError "expected monomorphic direct functional call"
    let mut signature := (← getConstInfo callee).type
    let mut arguments := []
    for arg in a do
      let .forallE _ ty rest .default := signature | throwError "functional call signature mismatch"
      arguments := arguments ++ [← expression ctx fuel arg (some (← scalar ty))]
      signature := rest.instantiate1 arg
    return .call callee.toString arguments
  throwError "unsupported functional operation/effect: {e}"
private def elementTerm : VectorElement → String
  | .i32 => ".i32" | .f64 => ".f64"
  | .u32 => ".u32" | .u8 => ".u8" | .bool => ".bool" | .string => ".string"
  | .record id => s!"(.record {id})"
private def typeTerm : Scalar → String
  | .i32 => ".i32" | .f64 => ".f64"
  | .unit => ".unit" | .u8 => ".u8" | .u32 => ".u32" | .usize => ".usize" | .bytes => ".bytes"
  | .bool => ".bool" | .str => ".str" | .string => ".string" | .record id => s!"(.record {id})"
  | .vector element => s!"(.vector {elementTerm element})"
  | .enumeration id => s!"(.enumeration {id})"
  | .optionalU32 => ".optionalU32"
  | .optionalRecord id => s!"(.optionalRecord {id})"
  | .enumResult id => s!"(.enumResult {id})"
  | .option payload => s!"(.option {typeTerm payload})"
  | .result ok err => s!"(.result {typeTerm ok} {typeTerm err})"
  | .u64 => ".u64"

private partial def optionalFieldTerm : OptionalField → String
  | .u32 => ".u32" | .u8 => ".u8" | .bool => ".bool" | .string => ".string"
  | .record id fields => s!"(.record {id} [" ++ String.intercalate "," (fields.map optionalFieldTerm) ++ "])"
  | .vector element item => s!"(.vector {elementTerm element} {optionalFieldTerm item})"

private def optionalFieldsTerm (fields : List OptionalField) : String :=
  "[" ++ String.intercalate "," (fields.map optionalFieldTerm) ++ "]"

private def stringTerm (value : String) : String :=
  "(String.ofList [" ++ String.intercalate "," (value.toList.map (fun c => s!"Char.ofNat {c.toNat}")) ++ "])"

private def compactLiteral (text : String) : Bool :=
  text.toByteArray.size > 256 && text.toList.all (fun character =>
    character == '\n' || character == '\t' || (32 ≤ character.toNat && character.toNat ≤ 126))

private def quotedLiteral (text : String) : String :=
  "(" ++ (Json.str text).compress ++ ")"

private def strLiteralArguments (text : String) : String :=
  -- The compact literal avoids re-elaborating a long Char list during source
  -- simplification. Other characters keep the exact explicit encoding.
  let term := if compactLiteral text then quotedLiteral text else stringTerm text
  term ++ " (by rw [Aeneas.Std.U32.max_eq]; decide +kernel)"

private def wordOpName : WordOp → String
  | .and => "and"
  | .or => "or"
  | .xor => "xor"

private def wordOpSource : WordOp → String
  | .and => "&&&"
  | .or => "|||"
  | .xor => "^^^"

private def termExpr : ScalarExpr → String
  | .unit => ".unit"
  | .vectorEmpty element => s!"(.vectorEmpty {elementTerm element})"
  | .enumLiteral id tag => s!"(.enumLiteral {id} ⟨{tag.val}, by decide⟩)"
  | .enumTag id value => s!"(.enumTag {id} {termExpr value})"
  | .optionalU32None => ".optionalU32None"
  | .optionalU32Some value => s!"(.optionalU32Some {termExpr value})"
  | .optionalRecordNone id => s!"(.optionalRecordNone {id})"
  | .optionalRecordSome id fields value =>
    s!"(.optionalRecordSome {id} {optionalFieldsTerm fields} {termExpr value})"
  | .param i => s!"(.param {i})"
  | .local i => s!"(.local {i})"
  | .literal v => s!"(.literal ⟨{v.val}, by decide⟩)"
  | .signedLiteral n _ => s!"(.signedLiteral ({n}) (by decide))"
  | .byteLiteral v => s!"(.byteLiteral ⟨{v.val}, by decide⟩)"
  | .cast target value => s!"(.cast {typeTerm target} {termExpr value})"
  | .byteSliceLength slice => s!"(.byteSliceLength {termExpr slice})"
  | .vectorLength element vector => s!"(.vectorLength {elementTerm element} {termExpr vector})"
  | .enumResultOk id value => s!"(.enumResultOk {id} {termExpr value})"
  | .enumResultErr id => s!"(.enumResultErr {id})"
  | .strLiteral text _ => "(.strLiteral " ++ strLiteralArguments text ++ ")"
  | .boolean b => s!"(.boolean {b})"
  | .equal a b => s!"(.equal {termExpr a} {termExpr b})"
  | .different a b => s!"(.different {termExpr a} {termExpr b})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"
  | .lessEqual a b => s!"(.lessEqual {termExpr a} {termExpr b})"
  | .greaterEqual a b => s!"(.greaterEqual {termExpr a} {termExpr b})"
  | .not a => s!"(.not {termExpr a})"
  | .record id fields => s!"(.record {id} [" ++ String.intercalate "," (fields.map termExpr) ++ "])"
  | .field id index base => s!"(.field {id} {index} {termExpr base})"
  | .none payload => s!"(.none {typeTerm payload})"
  | .some value => s!"(.some {termExpr value})"
  | .resultOk err value => s!"(.resultOk {typeTerm err} {termExpr value})"
  | .resultErr ok value => s!"(.resultErr {typeTerm ok} {termExpr value})"
  | .word op a b => s!"(.word .{wordOpName op} {termExpr a} {termExpr b})"
  | .wrap op a b => s!"(.wrap .{match op with | .add => "add" | .sub => "sub" | .shl => "shl" | .shr => "shr"} {termExpr a} {termExpr b})"
  | .complement a => s!"(.complement {termExpr a})"
  | .longLiteral v => s!"(.longLiteral ⟨{v.val}, by decide⟩)"
  | .longCmp op a b =>
    s!"(.longCmp .{match op with | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"} {termExpr a} {termExpr b})"

private def textOpTerm : TextOp → String
  | .isEmpty => ".isEmpty"
  | .toOwned => ".toOwned"
  | .asStr => ".asStr"
  | .trim => ".trim"

private def termCondition : Condition → String
  | .atom a => s!"(.atom {termExpr a})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"

mutual
private def term : Tree → String
  | .ret a => s!"(.ret {termExpr a})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .div a b => s!"(.div {termExpr a} {termExpr b})"
  | .rem a b => s!"(.rem {termExpr a} {termExpr b})"
  | .mul a b => s!"(.mul {termExpr a} {termExpr b})"
  | .vectorIndex element vector index =>
    s!"(.vectorIndex {elementTerm element} {termExpr vector} {termExpr index})"
  | .vectorRemoveFront element id vector =>
    s!"(.vectorRemoveFront {elementTerm element} {id} {termExpr vector})"
  | .vectorAppend element vector value =>
    s!"(.vectorAppend {elementTerm element} {termExpr vector} {termExpr value})"
  | .text op operand => s!"(.text {textOpTerm op} {termExpr operand})"
  | .wordArrayGet values index =>
    "(.wordArrayGet [" ++ String.intercalate "," (values.map termExpr) ++ s!"] {termExpr index})"
  | .byteSliceGet slice index => s!"(.byteSliceGet {termExpr slice} {termExpr index})"
  | .branch c y n => s!"(.branch {termCondition c} {term y} {term n})"
  | .matchEnum id subject arms =>
    s!"(.matchEnum {id} {termExpr subject} [" ++ String.intercalate "," (termEnumArms arms) ++ "])"
  | .matchEnumResult id tags subject ok err =>
    s!"(.matchEnumResult {id} {repr tags} {termExpr subject} {term ok} {term err})"
  | .matchOptionalU32 subject present absent =>
    s!"(.matchOptionalU32 {termExpr subject} {term present} {term absent})"
  | .matchOptionalRecord id fields subject present absent =>
    s!"(.matchOptionalRecord {id} {optionalFieldsTerm fields} {termExpr subject} {term present} {term absent})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {term body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
  | .call callee arguments => s!"(.call {reprStr callee} [" ++ String.intercalate "," (arguments.map termExpr) ++ "])"
  | .loop result states initial body => s!"(.loop {typeTerm result} [" ++
      String.intercalate "," (states.map typeTerm) ++ "] [" ++
      String.intercalate "," (initial.map termExpr) ++ "] " ++ termStep body ++ ")"
  | .matchOption subject no yes => s!"(.matchOption {termExpr subject} {term no} {term yes})"
  | .matchResult subject ok err => s!"(.matchResult {termExpr subject} {term ok} {term err})"
  | .shift op a b => s!"(.shift .{match op with | .left => "left" | .right => "right"} {termExpr a} {termExpr b})"
  | .byteArith op a b =>
    s!"(.byteArith .{match op with | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"} {termExpr a} {termExpr b})"
  | .longArith op a b =>
    s!"(.longArith .{match op with | .add => "add" | .sub => "sub"} {termExpr a} {termExpr b})"
private def termStep : LoopStep → String
  | .cont values => "(.cont [" ++ String.intercalate "," (values.map termExpr) ++ "])"
  | .done value => "(.done " ++ termExpr value ++ ")"
  | .branch c yes no => s!"(.branch {termCondition c} {termStep yes} {termStep no})"
  | .matchOptionalRecord id fields subject present absent =>
    s!"(.matchOptionalRecord {id} {optionalFieldsTerm fields} {termExpr subject} {termStep present} {termStep absent})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {termStep body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
private def termEnumArms : List (Nat × Tree) → List String
  | [] => []
  | (tag, arm) :: rest => s!"({tag}, {term arm})" :: termEnumArms rest
end

private partial def typeName (records : Array RecordInfo) : Scalar → String
  | .i32 => "I32" | .f64 => "UInt64"
  | .unit => "Unit" | .u8 => "U8" | .u32 => "U32" | .usize => "Usize" | .bytes => "(Slice U8)" | .bool => "Bool"
  | .str => "Aeneas.Std.Str" | .string => "_root_.String"
  | .enumeration id => s!"EnumType{id}"
  | .optionalU32 => "(Option U32)"
  | .optionalRecord id => "(Option " ++ typeName records (.record id) ++ ")"
  | .enumResult id => s!"(Aeneas.Std.core.result.Result EnumType{id} Unit)"
  | .vector element => "(Aeneas.Std.alloc.vec.Vec " ++ typeName records (elementScalar element) ++ ")"
  | .record id =>
    let record := records[id]!
    if record.product then "(" ++ typeName records record.fields[0]!.ty ++ " × " ++ typeName records record.fields[1]!.ty ++ ")"
    else "_root_." ++ record.declName.toString
  | .option payload => "(Option " ++ typeName records payload ++ ")"
  | .result ok err => "(Aeneas.Std.core.result.Result " ++ typeName records ok ++ " " ++ typeName records err ++ ")"
  | .u64 => "U64"
private def elementValueCtor : VectorElement → String
  | .i32 => "Value.signed" | .f64 => "Value.floatBits"
  | .u32 => "Value.uint" | .u8 => "Value.byte" | .bool => "Value.boolean" | .string => "Value.string"
  | .record id => s!"encodeRecord{id}"
private def valueCtor : Scalar → String
  | .i32 => "Value.signed" | .f64 => "Value.floatBits"
  | .unit => "Value.unit" | .u8 => "Value.byte" | .u32 => "Value.uint" | .usize => "Value.usize"
  | .bytes => "Value.bytes" | .str => "Value.str" | .bool => "Value.boolean" | .string => "Value.string"
  | .record id => s!"encodeRecord{id}"
  | .vector element => "(encodeVector " ++ elementTerm element ++ " " ++ elementValueCtor element ++ ")"
  | .enumeration id => s!"encodeEnum{id}"
  | .optionalU32 => "Value.optionalU32"
  | .optionalRecord id => s!"encodeOptionRecord{id}"
  | .enumResult id => s!"encodeEnumResult{id}"
  | .option payload => "(encodeOption " ++ valueCtor payload ++ ")"
  | .result ok err => "(encodeResult " ++ valueCtor ok ++ " " ++ valueCtor err ++ ")"
  | .u64 => "Value.long"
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
mutual
private def callees : Tree → List String
  | .call callee _ => [callee]
  | .branch _ yes no | .matchEnumResult _ _ _ yes no
  | .matchOptionalRecord _ _ _ yes no | .matchOptionalU32 _ yes no =>
    callees yes ++ callees no
  | .matchEnum _ _ arms => enumArmCallees arms
  | .bind _ value body => callees value ++ callees body
  | .loop _ _ _ body => stepCallees body
  | .matchOption _ no yes | .matchResult _ no yes => callees no ++ callees yes
  | _ => []

private def stepCallees : LoopStep → List String
  | .branch _ yes no | .matchOptionalRecord _ _ _ yes no => stepCallees yes ++ stepCallees no
  | .bind _ value body => callees value ++ stepCallees body
  | _ => []
private def enumArmCallees : List (Nat × Tree) → List String
  | [] => []
  | (_, arm) :: rest => callees arm ++ enumArmCallees rest
end

mutual
private def hasLoop : Tree → Bool
  | .loop .. => true
  | .branch _ yes no | .matchEnumResult _ _ _ yes no
  | .matchOptionalRecord _ _ _ yes no | .matchOptionalU32 _ yes no =>
    hasLoop yes || hasLoop no
  | .matchEnum _ _ arms => enumArmsHaveLoop arms
  | .bind _ value body => hasLoop value || hasLoop body
  | .matchOption _ no yes | .matchResult _ no yes => hasLoop no || hasLoop yes
  | _ => false
private def enumArmsHaveLoop : List (Nat × Tree) → Bool
  | [] => false
  | (_, arm) :: rest => hasLoop arm || enumArmsHaveLoop rest
end

private def hasOptionMatch : Tree → Bool
  | .matchOption .. => true
  | .branch _ yes no | .matchResult _ yes no => hasOptionMatch yes || hasOptionMatch no
  | .bind _ value body => hasOptionMatch value || hasOptionMatch body
  | _ => false
private def isOption : Scalar → Bool | .option _ => true | _ => false
private def hasResultMatch : Tree → Bool
  | .matchResult .. => true
  | .branch _ yes no | .matchOption _ yes no => hasResultMatch yes || hasResultMatch no
  | .bind _ value body => hasResultMatch value || hasResultMatch body
  | _ => false
private def isResult : Scalar → Bool | .result .. => true | _ => false

-- Read an actual kernel theorem's right-hand side; validate that its left-hand
-- side is this declaration applied to all binders in signature order.
private partial def equationBody (callee : Name) (type : Expr) (depth := 0) (levels : List Level := []) : MetaM Expr := do
  match type.consumeMData with
  | .forallE binder ty rest info => return .lam binder ty (← equationBody callee rest (depth+1) levels) info
  | eq =>
      unless head eq ``Eq 3 do throwError "expected source unfolding equality"
      let lhs := eq.getAppArgs[1]!
      unless lhs.getAppFn == mkConst callee levels && lhs.getAppArgs.toList == (List.range depth).reverse.map Expr.bvar do
        throwError "unfolding equation does not preserve source signature positions"
      return eq.getAppArgs[2]!

private inductive SourceLoopShape where
  | leaf (sourceType : Expr) (irType : Scalar)
  | pair (sourceType : Expr) (left right : SourceLoopShape)
private def SourceLoopShape.sourceType : SourceLoopShape → Expr
  | .leaf ty _ | .pair ty _ _ => ty
private def SourceLoopShape.types : SourceLoopShape → List Scalar
  | .leaf _ ty => [ty]
  | .pair _ left right => left.types ++ right.types
private partial def sourceLoopShape (ty : Expr) (fuel := 64) : ExportM SourceLoopShape := do
  if fuel == 0 then throwError "functional loop state depth exceeded"
  let unfolded ← withTransparency .reducible (whnf ty)
  if head unfolded ``Prod 2 then
    return .pair ty (← sourceLoopShape unfolded.getAppArgs[0]! (fuel-1))
      (← sourceLoopShape unfolded.getAppArgs[1]! (fuel-1))
  return .leaf ty (← scalar ty)
private def SourceLoopShape.build (shape : SourceLoopShape) (offset total : Nat) : Expr × Nat :=
  match shape with
  | .leaf _ _ => (.bvar (total-offset-1), offset+1)
  | .pair _ left right =>
    let (a, offset) := left.build offset total
    let (b, offset) := right.build offset total
    (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) left.sourceType right.sourceType a b, offset)
-- Reduce tuple projections without delta-reducing scalar literals/operators
-- into their implementation representations before the scalar reifier sees them.
private partial def loopProjection (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  match e with
  | .proj ``Prod index base =>
    let base := loopProjection base
    if head base ``Prod.mk 4 then loopProjection base.getAppArgs[index+2]!
    else mkProj ``Prod index base
  | _ =>
    if head e ``Prod.fst 3 then loopProjection (mkProj ``Prod 0 e.getAppArgs[2]!)
    else if head e ``Prod.snd 3 then loopProjection (mkProj ``Prod 1 e.getAppArgs[2]!)
    else e
private partial def flattenLoopValue (shape : SourceLoopShape)
    (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (value : Expr) : ExportM (List ScalarExpr) := do
  match shape with
  | .leaf _ ty =>
    return [← expression ctx fuel (loopProjection value) (some ty)]
  | .pair _ left right =>
    return (← flattenLoopValue left ctx fuel (mkProj ``Prod 0 value)) ++
      (← flattenLoopValue right ctx fuel (mkProj ``Prod 1 value))

private partial def reifyLoopStep (shape : SourceLoopShape) (result : Scalar)
    (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) : ExportM LoopStep := do
  if fuel == 0 then throwError "functional loop step depth exceeded"
  let e := e.consumeMData.headBeta
  let a := e.getAppArgs
  if let some body := uncurryApplication e then
    return ← reifyLoopStep shape result ctx locals (fuel-1) body
  if let .letE _ ty value body _ := e then
    let unfolded ← withTransparency .reducible (whnf ty)
    if head unfolded ``Prod 2 then
      return ← reifyLoopStep shape result ctx locals (fuel-1) (body.instantiate1 value)
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value (some ty)))
      (← reifyLoopStep shape result (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body)
  if head e ``ite 5 then
    return ← branchPredicate LoopStep.branch ctx fuel a[1]!
      (← reifyLoopStep shape result ctx locals (fuel-1) a[3]!)
      (← reifyLoopStep shape result ctx locals (fuel-1) a[4]!)
  if let some matcher ← matchMatcherApp? e then
    AeneasScalarMatcher.requireShape matcher.numParams matcher.numDiscrs matcher.remaining.size matcher.alts.size true
    let info ← getConstInfo matcher.matcherName
    let .forallE _ _ rest _ := info.type | throwError "expected loop matcher motive"
    let .forallE _ discrType rest _ := rest | throwError "expected loop matcher discriminant"
    if (← read).privateOptionalRecord && head discrType ``Option 1 then
      if let .optionalRecord id ← scalar discrType then
        let fields ← checkedOptionalShapes id
        let optionType := Scalar.optionalRecord id
        let subject ← expression ctx fuel matcher.discrs[0]! (some optionType)
        unless (← operandType ctx subject) == optionType do
          throwError "optional record loop matcher subject type mismatch"
        let (present, absent) ← reifyOptionalBranches "optional record" discrType matcher.motive matcher.alts rest
          (fun body => reifyLoopStep shape result (some (.local locals, .record id) :: ctx) (locals+1) (fuel-1) body)
          (fun body => reifyLoopStep shape result (none :: ctx) locals (fuel-1) body)
        return .matchOptionalRecord id fields subject present absent
    let ty ← matcherScalar discrType
    let subject ← expression ctx fuel matcher.discrs[0]! (some ty)
    checkMatcherSubject ctx subject ty
    let mut rest := rest
    let mut cases : List (ScalarExpr × LoopStep) := []
    let mut fallback : Option LoopStep := none
    for i in [:matcher.alts.size] do
      let .forallE _ altType next _ := rest | throwError "missing loop matcher alternative type"
      let .forallE _ binderType patternType _ := altType | throwError "unsupported loop matcher alternative"
      let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit loop matcher alternative"
      unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
        throwError "unsupported dependent loop pattern"
      let pattern := patternType.getAppArgs[0]!
      if i+1 == matcher.alts.size then
        unless ← isDefEq binderType discrType do throwError "expected loop scalar fallback"
        unless pattern == .bvar 0 do throwError "expected exhaustive loop fallback"
        fallback := some (← reifyLoopStep shape result (some (subject,ty) :: ctx) locals (fuel-1) body)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk loop alternative"
        cases := cases ++ [(← AeneasScalarMatcher.patternLiteral ty pattern,
          ← reifyLoopStep shape result (none :: ctx) locals (fuel-1) body)]
      rest := next
    let some otherwise := fallback | throwError "missing loop scalar fallback"
    return cases.foldr (fun (tag,arm) next => .branch (.atom (.equal subject tag)) arm next) otherwise
  if head e ``Aeneas.Std.Result.ok 2 then
    let value := a[1]!.consumeMData.headBeta
    if head value ``Aeneas.Std.ControlFlow.cont 3 then
      return .cont (← flattenLoopValue shape ctx fuel value.getAppArgs[2]!)
    if head value ``Aeneas.Std.ControlFlow.done 3 then
      return .done (← expression ctx fuel value.getAppArgs[2]! (some result))
    throwError "expected explicit loop continuation/completion"
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    let .lam _ binderType body .default := continuationLambda alpha continuation | throwError "expected explicit loop bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation in loop"
      return .bind .unit
        (← branchPredicate Tree.branch ctx fuel value.getAppArgs[0]! (.ret .unit) .assertFail true)
        (← reifyLoopStep shape result (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body)
    unless ← isDefEq alpha binderType do throwError "loop bind signature mismatch"
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false true (some ty))
      (← reifyLoopStep shape result (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  throwError "unsupported functional loop operation/effect: {e}"

private structure SourceLoopProof where
  shape : SourceLoopShape
  helper : Name
  equation : Name
  arguments : List ScalarExpr
  result : Scalar
  initial : List ScalarExpr
  step : LoopStep
  matchers : List Name
  textCalls : List Name

-- Pinned Aeneas emits one named local body helper per loop header. Discover it
-- from the elaborated callback and its Result/ControlFlow type, never from a
-- benchmark name or a fixed number/order of state and captured parameters.
private def reifyLoopHeader (moduleName : Name) (parameters : List Scalar)
    (result : Scalar) (e : Expr) : ExportM (Tree × SourceLoopProof) := do
  unless head e ``Aeneas.Std.loop 4 do throwError "expected Aeneas loop header"
  let args := e.getAppArgs
  let shape ← sourceLoopShape args[0]!
  let env ← getEnv
  let mut candidates : List Name := []
  for used in args[2]!.getUsedConstants do
    if let some owner := env.getModuleIdxFor? used then
      if env.header.moduleNames[owner.toNat]? == some moduleName then
        let info ← getConstInfo used
        if info.levelParams.isEmpty then
          let mut resultType := info.type
          while let .forallE _ _ body _ := resultType do resultType := body
          if head resultType ``Aeneas.Std.Result 1 &&
              head resultType.getAppArgs[0]! ``Aeneas.Std.ControlFlow 2 then
            candidates := candidates ++ [used]
  let [helper] := candidates | throwError "expected one local monomorphic loop body helper"
  let count := shape.types.length
  unless count ≤ 256 do throwError "functional loop state budget exceeded"
  let packed := (shape.build 0 count).1
  let mut applied := (mkApp (args[2]!.liftLooseBVars 0 count) packed).headBeta
  for _ in [:32] do
    if applied.getAppFn == mkConst helper then break
    if let some unfolded ← unfoldDefinition? applied (ignoreTransparency := true) then
      applied := unfolded.consumeMData.headBeta
    else
      let reduced ← withTransparency .reducible (whnf applied)
      if reduced == applied then throwError "unsupported loop callback normalization"
      applied := reduced
  unless applied.getAppFn == mkConst helper do throwError "unsupported loop callback application"
  let outer := ((parameters.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse
  let ctx := ((shape.types.zipIdx).map (fun (ty,i) => some (ScalarExpr.local i,ty))).reverse ++ outer
  let mut signature := (← getConstInfo helper).type
  let mut operands := []
  let mut normalized := #[]
  for arg in applied.getAppArgs do
    let .forallE _ ty rest .default := signature | throwError "loop body helper signature mismatch"
    let arg := loopProjection arg
    operands := operands ++ [← expression ctx 64 arg (some (← scalar ty))]
    normalized := normalized.push arg
    signature := rest.instantiate1 arg
  let expected := mkApp (mkConst ``Aeneas.Std.Result [.zero])
    (mkApp2 (mkConst ``Aeneas.Std.ControlFlow [.zero,.zero]) args[0]! args[1]!)
  unless ← isDefEq signature expected do throwError "loop body state/result signature mismatch"
  let some equation ← getUnfoldEqnFor? helper (nonRec := true) | throwError "loop body has no unfolding theorem"
  let body ← equationBody helper (← getConstInfo equation).type
  let mut matchers := []
  let mut textCalls := []
  for used in body.getUsedConstants do
    if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
    if (← read).borrowedText && (← borrowedTextCall used).isSome then
      unless validName used.toString do throwError "invalid borrowed text source name"
      textCalls := textCalls ++ [used]
    if (← literalConst? used).isSome && validName used.toString then textCalls := textCalls ++ [used]
    if ordNames.contains used then textCalls := textCalls ++ [used]
  let step ← reifyLoopStep shape result ctx count 64 (mkAppN body normalized).headBeta
  let initial ← flattenLoopValue shape outer 64 args[3]!
  return (.loop result shape.types initial step,
    ⟨shape, helper, equation, operands, result, initial, step, matchers, textCalls⟩)

-- Keep ordinary scalar export unchanged. Closed units may additionally admit
-- pinned Aeneas named loop headers, with proof metadata retained for the
-- independent source-certificate producer. This is not an unchecked export path.
private partial def declarationWithLoops (moduleName : Name) (e t : Expr)
    (params : List Scalar := []) : ExportM (List Scalar × Scalar × Tree × Option SourceLoopProof) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ signatureTy rest .default =>
      unless ← isDefEq ty signatureTy do throwError "source parameter signature mismatch"
      declarationWithLoops moduleName body rest (params ++ [← scalar signatureTy])
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      let resultType ← scalar result.getAppArgs[0]!
      if (← read).signedFields then
        unless resultType == .i32 && (params matches [.record _]) do
          throwError "expected a direct signed field on a flat record"
      if head body ``Aeneas.Std.loop 4 then
        let (tree, proof) ← reifyLoopHeader moduleName params resultType body
        return (params, resultType, tree, some proof)
      let tree ← reify ((params.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse
        0 64 body false true (some resultType)
      return (params, resultType, tree, none)

private structure RequestedHost where
  functionName : String
  externalName : String

private def loadHosts (file : String) : IO (List RequestedHost) := do
  let input ← IO.FS.readFile file
  let result : Except String (List RequestedHost) := do
    let entries ← (← Json.parse input).getArr?
    entries.toList.mapM fun entry => do
      let keys := (← entry.getObj?).toArray.map Prod.fst
      unless keys.size == 2 && keys.contains "name" && keys.contains "symbol" do
        throw "unexpected functional host descriptor"
      return ⟨← (← entry.getObjVal? "name").getStr?, ← (← entry.getObjVal? "symbol").getStr?⟩
  let .ok hosts := result | throw (IO.userError "invalid functional host declaration list")
  let functionNames := hosts.map (·.functionName)
  let externalNames := hosts.map (·.externalName)
  unless !hosts.isEmpty && hosts.length ≤ 256 &&
      functionNames.all validName && externalNames.all (fun externalName =>
        validName externalName && !externalName.contains '.') &&
      functionNames.eraseDups.length == hosts.length && externalNames.eraseDups.length == hosts.length do
    throw (IO.userError "invalid or duplicate functional host binding")
  return hosts

private partial def hostedTypes (wireRecords : Bool) (signature : Expr) (parameters : List Scalar := []) :
    ExportM (List Scalar × Scalar) := do
  if let .forallE _ ty rest .default := signature then
    unless !rest.hasLooseBVars do throwError "dependent opaque host signature"
    hostedTypes wireRecords rest (parameters ++ [← scalar ty])
  else
    unless head signature ``Aeneas.Std.Result 1 do throwError "functional host requires Result"
    let result ← scalar signature.getAppArgs[0]!
    match result with
    | .optionalRecord _ =>
      unless wireRecords do
        throwError "optional record host results require --host-wire-records"
    | .unit | .u32 | .bool | .string => pure ()
    | _ => throwError "structural functional host results require a separate checked boundary"
    return (parameters, result)

private structure ClosedDeclaration where
  callee : String
  parameters : List Scalar
  result : Scalar
  tree : Tree
  equation : Name
  matchers : List Name
  textCalls : List Name
  loopInfo : Option SourceLoopProof

-- A structural pair here represents the *successful* state transition.
-- Its effectful interpretation still requires a separate Rust place witness.
private def pairUpdate (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let #[receiver, result] := records | return false
  let [word] := receiver.fields.toList | return false
  let [left, right] := result.fields.toList | return false
  unless entry.loopInfo.isNone && entry.result == .record 1 &&
      receiver.complete && !receiver.erased && !receiver.product && word.ty == .u32 &&
      result.complete && !result.erased && result.product && result.declName.toString == "_product1" &&
      right.ty == .record 0 do return false
  match entry.parameters, entry.tree with
  | [.record 0, .record 0], .ret (.record 1 [.param 1, .record 0 [.literal _]]) =>
      return left.ty == .record 0
  | [.record 0], .bind .u32 (.add (.field 0 0 (.param 0)) (.literal _))
      (.bind .u32 (.add (.local 0) (.literal _))
        (.ret (.record 1 [.local 1, .record 0 [.local 1]]))) =>
      return left.ty == .u32
  | _, _ => return false

-- A move or conditional move takes the payload from exactly one parameter.
-- Either branch can represent None, including when the value is an empty String.
private def scalarOptionValue (entry : ClosedDeclaration) : Bool := Id.run do
  let .option payload := entry.result | return false
  unless (payload == .i32 || payload == .string) && entry.loopInfo.isNone do return false
  let ps := entry.parameters
  match entry.tree with
  | .ret (.some (.param 0)) => return ps == [payload]
  | .branch (.atom (.param flag)) (.ret (.some (.param value))) (.ret (.none ty))
  | .branch (.atom (.param flag)) (.ret (.none ty)) (.ret (.some (.param value))) =>
    return ps.length == 2 && ty == payload && ps[flag]? == some .bool && ps[value]? == some payload
  | _ => return false

-- A fresh, flat record constructed in both arms. Ordinary fields move
-- the same argument on each path. An optional field is present in
-- exactly one arm, including when its payload is false or zero.
private def optionFields (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let .record id := entry.result | return false
  let some layout := records[id]? | return false
  let .branch (.atom (.param flag)) (.ret (.record l yes)) (.ret (.record r no)) := entry.tree
    | return false
  let ps := entry.parameters
  unless layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone &&
      l == id && r == id && layout.fields.size == yes.length && yes.length == no.length &&
      ps[flag]? == some .bool && ps.all (fun ty => ty == .bool || ty == .u32) do return false
  let mut found := false
  for f in layout.fields, a in yes, b in no do
    match f.ty, a, b with
    | .option payload, .some (.param i), .none ty
    | .option payload, .none ty, .some (.param i) =>
      unless ty == payload && ps[i]? == some payload do return false
      found := true
    | ty, .param i, .param j =>
      unless i == j && ps[i]? == some ty do return false
    | _, _, _ => return false
  return found

-- Only direct projection, plain argument or literal branches are exposed.
-- Conditional control flow, calls, and effects require separate authority.
private def directReturn (parameters : List Scalar) (bound : Option Scalar)
    (result : Scalar) (tree : Tree) : Bool := Id.run do
  let argument : Scalar → ScalarExpr → Bool := fun ty e =>
    match e with
    | .local 0 => bound == some ty
    | .param i => parameters[i]? == some ty
    | .literal _ => ty == .u32
    | .signedLiteral .. => ty == .i32
    | .boolean _ => ty == .bool
    | _ => false
  let .ret x := tree | return false
  match result, x with
  | .result ok err, .resultOk other v => return other == err && argument ok v
  | .result ok err, .resultErr other v => return other == ok && argument err v
  | .u32, _ | .bool, _ | .i32, _ => return argument result x
  | _, _ => return false

private def isLeaf (x : Scalar) := x == .u32 || x == .bool
private def isResultInputLeaf (x : Scalar) := isLeaf x || x == .i32

private def textResultBody (entry : ClosedDeclaration) : Bool := Id.run do
  let .branch (.atom (.param flag)) yes no := entry.tree | return false
  let ps := entry.parameters
  let success : Tree → Bool
    | .bind .string (.text .toOwned (.param view))
        (.ret (.resultOk .u32 (.local 0))) => ps[view]? == some .str
    | _ => false
  let failure : Tree → Bool
    | .ret (.resultErr .string (.literal _)) => ps.length == 2
    | .ret (.resultErr .string (.param code)) => ps.length == 3 && ps[code]? == some .u32
    | _ => false
  return entry.loopInfo.isNone && entry.result == .result .string .u32 &&
    ps[flag]? == some .bool && ((success yes && failure no) || (success no && failure yes))

-- Charon distinguishes a wildcard from an unused payload binding at the ABI.
private def optionResultBody (entry : ClosedDeclaration) : Bool := Id.run do
  let .option input :: rest := entry.parameters | return false
  let .result ok err := entry.result | return false
  let .matchOption (.param 0) no yes := entry.tree | return false
  return entry.loopInfo.isNone && (input :: ok :: err :: rest).all isLeaf &&
    directReturn entry.parameters none entry.result no &&
    directReturn entry.parameters (some input) entry.result yes

private def flatResultRecord (r : RecordInfo) : Bool :=
  r.complete && !r.product && !r.erased && !r.fields.isEmpty && decide (r.fields.size ≤ 64) &&
    r.fields.all (fun f => isResultInputLeaf f.ty)

private def resultInputBody (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let .result ok err :: rest := entry.parameters | return false
  let .matchResult (.param 0) yes no := entry.tree | return false
  let output := match entry.result with
    | .result a b => isLeaf a && isLeaf b
    | ty => isResultInputLeaf ty
  let arm : Scalar → Tree → Bool := fun payload tree => Id.run do
    if let .record id := payload then
      let .ret (.field owner index (.local 0)) := tree | return false
      let some layout := records[id]? | return false
      let some field := layout.fields[index]? | return false
      return owner == id && field.ty == entry.result
    return isResultInputLeaf payload && directReturn entry.parameters (some payload) entry.result tree
  return entry.loopInfo.isNone && output && rest.all isResultInputLeaf &&
    arm ok yes && arm err no

-- Only a checked selector or one or two ordered constant reads from
-- one receiver are admitted. The vector decoder below is for the pure source obligation.
-- It does not authorize copying the array at the JavaScript boundary.
private def liveIndexBody (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  if let [.option (.vector element)] := entry.parameters then
    let .matchOption (.param 0) (.ret fallback)
        (.vectorIndex item (.local 0) (.cast .usize (.literal k))) := entry.tree | return false
    unless item == element && entry.result == elementScalar element &&
        entry.loopInfo.isNone && k.val < 4294967295 do return false
    return match element, fallback with
      | .u32, .literal _ | .bool, .boolean _ => true
      | _, _ => false
  if let [.record id] := entry.parameters then
    let some layout := records[id]? | return false
    let [field] := layout.fields.toList | return false
    let .vector element := field.ty | return false
    let .vectorIndex item (.field parent 0 (.param 0)) (.cast .usize (.literal k)) := entry.tree
      | return false
    return layout.complete && !layout.erased && !layout.product && id == parent &&
      field.label != "__proto__" && !field.label.isEmpty && k.val < 4294967295 &&
      (element == .u32 || element == .bool) && item == element &&
      entry.result == elementScalar element && entry.loopInfo.isNone
  if let [.vector element] := entry.parameters then
    unless (element == .u32 || element == .bool || element == .i32) && entry.result == elementScalar element &&
        entry.loopInfo.isNone do return false
    let lookup : Tree → Bool := fun
      | .vectorIndex item (.param 0) (.cast .usize (.literal k)) => item == element && k.val < 4294967295
      | _ => false
    match entry.tree with
    | .bind .u32 first (.bind .u32 second (.add (.local 0) (.local 1)))
    | .bind .u32 first (.bind .u32 second (.sub (.local 0) (.local 1))) =>
        return element == .u32 && lookup first && lookup second
    | tree => return lookup tree

  let [.vector element, .u32] := entry.parameters | return false
  unless (element == .u32 || element == .bool || element == .i32) && entry.result == elementScalar element &&
      entry.loopInfo.isNone do return false
  let suffix := fun (input : ScalarExpr) (slot : Nat) (tail : Tree) =>
    match tail with
    | .bind .usize (.ret (.cast .usize value)) (.vectorIndex item (.param 0) (.local index)) =>
      item == element && index == slot && match input, value with
        | .param 1, .param 1 | .local 0, .local 0 => true
        | _, _ => false
    | _ => false
  match entry.tree with
  | .bind .u32 (.add (.param 1) (.literal _)) tail
  | .bind .u32 (.sub (.param 1) (.literal _)) tail => return suffix (.local 0) 1 tail
  | tree => return suffix (.param 1) 0 tree

-- Pure state results do not distinguish an owned move from a mutable
-- parameter. These shapes still need an independent Rust ABI witness.
private def liveUpdateSteps (element : VectorElement) (slot : Nat) :
    Tree → Option (List Nat)
  | .bind (.vector ty) (.vectorAppend item base (.param arg)) tail => do
    guard (ty == element && item == element)
    match slot, base with
    | 0, .param 0 => pure ()
    | n+1, .local i => guard (i == n)
    | _, _ => none
    return arg :: (← liveUpdateSteps element (slot+1) tail)
  | .vectorAppend item base (.param arg) => do
    guard (item == element)
    match slot, base with
    | 0, .param 0 => pure ()
    | n+1, .local i => guard (i == n)
    | _, _ => none
    return [arg]
  | _ => none

-- One ordered front removal, optionally following the source's single push.
-- Never infer public mutability or the splice protocol from a pure result.
private def frontRemovePushes (records : Array RecordInfo) (entry : ClosedDeclaration) : Option Nat := do
  guard entry.loopInfo.isNone
  let .vector item :: args := entry.parameters | none
  let .record id := entry.result | none
  let some product := records[id]? | none
  guard (product.product && product.fields.toList.map (·.ty) == [elementScalar item, .vector item])
  match item, args, entry.tree with
  | .u32, [.u32], .bind (.vector .u32) (.vectorAppend .u32 (.param 0) (.param 1))
      (.vectorRemoveFront .u32 ret (.local 0)) =>
    guard (id == 0 && records.size == 1 && ret == id)
    return 1
  | .record row, [], .vectorRemoveFront (.record actual) ret (.param 0) =>
    let some record := records[row]? | none
    guard (id == 1 && row == 0 && records.size == 2 && ret == id && row == actual && !record.product && !record.erased && record.complete &&
      !record.fields.isEmpty && record.fields.all (fun f => f.ty == .u32 || f.ty == .bool))
    return 0
  | _, _, _ => none

private def liveUpdateCount (entry : ClosedDeclaration) : Option Nat := do
  let .vector element :: args := entry.parameters | none
  guard ((element == .u32 || element == .bool || element == .i32) && entry.result == .vector element &&
    entry.loopInfo.isNone && args.all (· == elementScalar element))
  if args.isEmpty then
    let .ret (.param 0) := entry.tree | none
    return 0
  let order ← liveUpdateSteps element 0 entry.tree
  guard (element != .i32 || order.length == 1)
  guard (order.all (fun i => i > 0 && i ≤ args.length) &&
    (List.range args.length).all (fun i => order.contains (i+1)))
  return order.length

-- Match the original source only on the dense vector domain. The JSON
-- equality and the callee decoding claims remain unconditional.
private def liveUpdateProof (count : Nat) : String × String × List String :=
  if count == 0 then ("","",[]) else
  let slots := List.range count
  let room := slots.map fun n => s!"room{n}"
  let facts := slots.map fun n =>
    let offset := if n == 0 then "" else s!" + {n}"
    s!"  have room{n} : p0.val.length{offset} < 4294967295 := by omega\n"
  (s!" (capacity : p0.val.length + {count} ≤ 4294967295)", String.join facts, room)

private structure DecodeCheck where
  binder : String
  input : String
  decoder : String

private def DecodeCheck.source (check : DecodeCheck) : String :=
  check.decoder ++ " " ++ check.input

private def DecodeCheck.binding (check : DecodeCheck) : String :=
  s!"let some {check.binder} := {check.source} | .fail .undef"

-- Reuse exact aggregate decoding for actual calls and functional loop results.
private structure ParameterPlan where
  pattern : String
  source : String
  patternIsBinding : Bool := false
  checks : List DecodeCheck := []
  recordCodecs : List Nat := []
  vectorCodecs : List VectorElement := []
  optionalVectors : List VectorElement := []
  optionalScalars : List String := []
  enumCodecs : List Nat := []
  optionalRecordCodecs : List Nat := []

private def vectorDecoderName : VectorElement → String
  | .i32 => "decodePrivateVectorI32"
  | .f64 => "decodePrivateVectorF64"
  | .u32 => "decodePrivateVectorU32"
  | .u8 => "decodePrivateVectorU8"
  | .bool => "decodePrivateVectorBool"
  | .string => "decodePrivateVectorString"
  | .record id => s!"decodePrivateVectorRecord{id}"

private def enumDecoderName (id : Nat) : String := s!"decodePrivateEnum{id}"

private def enumLiteralDecoderName (id index : Nat) : String :=
  s!"{enumDecoderName id}_literal{index}"

private def optionalRecordDecoderName (id : Nat) : String := s!"decodePrivateOptionalRecord{id}"

private partial def parameterPlan (records : Array RecordInfo) (ty : Scalar) (stem : String)
    (privateVectors privateEnums : Bool) (fuel := 256) (optionalRecords := false)
    (liveIndex := false) (optionResults := false) (resultInputs := false) : IO ParameterPlan := do
  if fuel == 0 then throw (IO.userError "record codec depth exceeded")
  match ty with
  | .enumResult _ => throw (IO.userError "functional enum result parameters require a separate decoder")
  | .option (.vector element) =>
    unless liveIndex && (element == .u32 || element == .bool) do
      throw (IO.userError "Aeneas option parameters are outside current admission")
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalVectors := [element]
      checks := [⟨stem, raw, vectorDecoderName element ++ "Option"⟩] }
  | .option payload =>
    unless optionResults && (payload == .u32 || payload == .bool) do
      throw (IO.userError "Aeneas option parameters are outside current admission")
    let raw := stem ++ "raw"
    let item := if payload == .u32 then "decodeWord" else "decodeFlag"
    let decoder := "AeneasPrivateDecoders." ++ item
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalScalars := [decoder ++ "_roundtrip"]
      checks := [⟨stem, raw, "AeneasPrivateDecoders.decodeMaybe " ++ decoder⟩] }
  | .result a b =>
    unless resultInputs do throw (IO.userError "Rust Result inputs require a separate decoder")
    let decoder : Scalar → IO String
      | .u32 => pure "AeneasPrivateDecoders.decodeWord"
      | .bool => pure "AeneasPrivateDecoders.decodeFlag"
      | .i32 => pure "AeneasPrivateDecoders.decodeSigned"
      | .record id => pure s!"decodeResultPayload{id}"
      | _ => throw (IO.userError "unsupported Rust Result payload")
    let pair := (← decoder a) ++ " " ++ (← decoder b)
    let rule : Scalar → String
      | .record id => s!"decodeResultPayload{id}_roundtrip"
      | _ => "(fun _ => rfl)"
    let codec := "AeneasPrivateDecoders.decodeDataResult"
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalScalars := [codec ++ "_roundtrip " ++ valueCtor a ++ " " ++ valueCtor b ++ " " ++ pair ++
        " " ++ rule a ++ " " ++ rule b]
      checks := [⟨stem, raw, codec ++ " " ++ pair⟩] }
  | .optionalRecord id =>
    unless optionalRecords && records[id]!.fields.all (fun field =>
      [.u32, .u8, .bool, .string].contains field.ty) do
      throw (IO.userError "functional optional record parameters require a separate decoder")
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalRecordCodecs := [id]
      checks := [⟨stem, raw, optionalRecordDecoderName id⟩] }
  | .vector element =>
      unless privateVectors do
        throw (IO.userError "functional vector parameters require a separate decoder")
      let raw := stem ++ "raw"
      return {
        pattern := raw
        source := stem
        patternIsBinding := true
        vectorCodecs := [element]
        checks := [⟨stem, raw, vectorDecoderName element⟩] }
  | .enumeration id =>
      unless privateEnums do
        throw (IO.userError "functional enum parameters require a separate decoder")
      let raw := stem ++ "raw"
      return {
        pattern := raw
        source := stem
        patternIsBinding := true
        enumCodecs := [id]
        checks := [⟨stem, raw, enumDecoderName id⟩] }
  | .record id =>
      let record := records[id]!
      unless record.variants.isEmpty do
        let raw := stem ++ "raw"
        return {
          pattern := raw
          source := stem
          patternIsBinding := true
          checks := [⟨stem, raw, s!"decodePayload{id}"⟩] }
      let fields ← record.fields.toList.zipIdx |>.mapM (fun (field,index) =>
        parameterPlan records field.ty s!"{stem}f{index}" privateVectors privateEnums (fuel-1) optionalRecords)
      return {
        pattern := s!"(Value.record {id} [" ++ String.intercalate "," (fields.map (·.pattern)) ++ "])"
        source := "(_root_." ++ record.ctor.toString ++ " " ++ String.intercalate " " (fields.map (·.source)) ++ ")"
        checks := fields.flatMap (·.checks)
        recordCodecs := id :: fields.flatMap (·.recordCodecs)
        vectorCodecs := fields.flatMap (·.vectorCodecs)
        enumCodecs := fields.flatMap (·.enumCodecs)
        optionalRecordCodecs := fields.flatMap (·.optionalRecordCodecs) }
  | _ => return {pattern := s!"({valueCtor ty} {stem})", source := stem}

private def aggregateRoundtripRules (plans : List ParameterPlan) : List String :=
  (plans.flatMap (·.recordCodecs)).eraseDups.map (fun id => s!"encodeRecord{id}") ++
    (plans.flatMap (·.checks)).filterMap (fun check =>
      if check.decoder.startsWith "decodePayload" then some (check.decoder ++ "_roundtrip") else none) ++
    (plans.flatMap (·.vectorCodecs)).eraseDups.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    (plans.flatMap (·.optionalScalars)).eraseDups ++
    (plans.flatMap (·.optionalVectors)).eraseDups.map (fun element => vectorDecoderName element ++ "Option_roundtrip") ++
    (plans.flatMap (·.enumCodecs)).eraseDups.map (fun id => enumDecoderName id ++ "_roundtrip") ++
    (plans.flatMap (·.optionalRecordCodecs)).eraseDups.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")

private def decodePattern (records : Array RecordInfo) (ty : Scalar) (stem : String) :
    IO (String × String) := do
  let plan ← parameterPlan records ty stem false false
  return (plan.pattern, plan.source)

private def payloadSlotDefaultText : Scalar → String
  | .u8 => "Value.byte (U8.ofNatCore 0 (by decide))"
  | .bool => "Value.boolean false"
  | _ => "Value.uint (U32.ofNatCore 0 (by decide))"
-- Encoder by constructor, decoder by tag, and the roundtrip the call
-- decoders use. The decoder does not check unused slots; it is only ever
-- applied to values the encoder produced (no payload enum reaches the
-- export boundary or a loop state).
private def payloadCodec (records : Array RecordInfo) (id : Nat) : String :=
  let record := records[id]!
  let ty := "_root_." ++ record.declName.toString
  let slots := (List.range record.fields.size).drop 1
  let encodeArms := record.variants.toList.zipIdx.map fun ((ctor, own), tag) =>
    let binders := (List.range own.size).map (fun k => s!"f{k}")
    let values := slots.map fun slot =>
      match own.idxOf? slot with
      | some k => valueCtor record.fields[slot]!.ty ++ s!" f{k}"
      | none => payloadSlotDefaultText record.fields[slot]!.ty
    s!"  | _root_.{ctor} " ++ String.intercalate " " binders ++ s!" => Value.record {id} [Value.uint (U32.ofNatCore {tag} (by decide))," ++
      String.intercalate "," values ++ "]\n"
  let decodeArms := record.variants.toList.zipIdx.map fun ((ctor, own), tag) =>
    let build := s!"some (_root_.{ctor} " ++ String.intercalate " " ((List.range own.size).map (fun k => s!"a{k}")) ++ ")"
    let body := if own.isEmpty then build else
      "match " ++ String.intercalate ", " (own.toList.map (fun slot => s!"x{slot}")) ++ " with\n      | " ++
        String.intercalate ", " (own.toList.zipIdx.map (fun (slot, k) => s!"{valueCtor records[id]!.fields[slot]!.ty} a{k}")) ++
        s!" => {build}\n      | " ++ String.intercalate ", " (own.toList.map (fun _ => "_")) ++ " => none"
    s!"    if t.bv = (U32.ofNatCore {tag} (by decide)).bv then\n      {body}\n    else\n"
  s!"def encodeRecord{id} (value : {ty}) : Value := match value with\n" ++ String.join encodeArms ++
  s!"def decodePayloadLax{id} : Value → Option {ty}\n  | Value.record {id} [Value.uint t," ++
    String.intercalate "," (slots.map (fun slot => s!"x{slot}")) ++ "] =>\n" ++ String.join decodeArms ++ "    none\n  | _ => none\n" ++
  -- Exact: only a value the encoder produces decodes.
  s!"def decodePayload{id} (value : Value) : Option {ty} := match decodePayloadLax{id} value with\n" ++
  s!"  | some item => if AeneasScalar.sameValue (encodeRecord{id} item) value then some item else none\n  | none => none\n" ++
  s!"theorem decodePayload{id}_roundtrip (value : {ty}) : decodePayload{id} (encodeRecord{id} value) = some value := by\n" ++
  s!"  cases value <;> simp [decodePayload{id}, decodePayloadLax{id}, encodeRecord{id}, AeneasScalar.sameValue, AeneasScalar.sameValues, AeneasScalar.u32_literal_bv_eq]\n" ++
  s!"theorem decodePayload{id}_sound (value : Value) (item : {ty}) (h : decodePayload{id} value = some item) : encodeRecord{id} item = value := by\n" ++
  s!"  simp only [decodePayload{id}] at h\n  cases hl : decodePayloadLax{id} value with\n  | none => simp [hl] at h\n  | some found =>\n" ++
  s!"    simp only [hl] at h\n    by_cases hs : AeneasScalar.sameValue (encodeRecord{id} found) value = true\n" ++
  s!"    · simp [hs] at h; subst h; exact AeneasScalar.sameValue_eq _ _ hs\n    · simp [hs] at h\n" ++
  s!"#print axioms decodePayload{id}_roundtrip\n#print axioms decodePayload{id}_sound\n"
private def codecDefinitions (records : Array RecordInfo) : IO String := do
  let mut emitted : List Nat := []
  let mut code := ""
  while emitted.length < records.size do
    let before := emitted.length
    for id in [:records.size] do
      let record := records[id]!
      let ready := record.fields.all (fun f => match f.ty with | .record nested | .vector (.record nested) => emitted.contains nested | _ => true)
      if !emitted.contains id && ready && !record.variants.isEmpty then
        code := code ++ payloadCodec records id
        emitted := emitted ++ [id]
      else if !emitted.contains id && ready then
        let values := record.fields.toList.map (fun f => valueCtor f.ty ++ " (_root_." ++ f.projection.toString ++ " value)")
        let binder := if record.fields.isEmpty then "_value" else "value"
        code := code ++ s!"def encodeRecord{id} ({binder} : {typeName records (.record id)}) : Value := Value.record {id} [" ++ String.intercalate "," values ++ "]\n"
        emitted := emitted ++ [id]
    if emitted.length == before then throw (IO.userError "cyclic record codecs")
  return code
private def optionalRecordSimp : List String :=
  ["optionalRecordPayloadMatches", "optionalRecordFieldsMatch", "optionalRecordFieldMatches",
    "Nat.beq_refl", "Bool.true_and"]

private def nestedOptionalRecordSimp (codecs : List String) : List String :=
  ["AeneasScalar.optionalRecordVectorFits", "AeneasScalar.optionalRecordVectorFields",
     "optionalVectorElement", "decide_true", "encodeVector", "Bool.and_true"] ++ codecs

private def optionalRecordCodecDefinitions (records : Array RecordInfo) (ids : List Nat)
    (nested : Bool) : IO String := do
  let codecs := (List.range records.size).map fun id => s!"encodeRecord{id}"
  let mut code := ""
  for id in ids do
    let payloadType := typeName records (.record id)
    let fields ← match optionalShapes records nested id with
      | .ok shape => pure (optionalFieldsTerm shape)
      | .error error => throw (IO.userError error)
    let simpScope := if nested then
      "section\nattribute [local simp] " ++ String.intercalate " "
        (["evalOptionalRecord", s!"encodeOptionRecord{id}", "encodeOptionalRecord"] ++
          optionalRecordSimp ++ nestedOptionalRecordSimp codecs) ++ "\n"
      else ""
    let finish := if nested then "  cases value <;> simp\n" else "  cases value <;> rfl\n"
    code := code ++
      s!"def encodeOptionRecord{id} : Option {payloadType} → Value := encodeOptionalRecord {id} encodeRecord{id}\n" ++
      s!"theorem optional_record_none{id} : encodeOptionRecord{id} none = Value.optionalRecord {id} none := rfl\n" ++
      s!"theorem optional_record_some{id} (payload : {payloadType}) :\n" ++
      s!"  encodeOptionRecord{id} (some payload) = Value.optionalRecord {id} (some (encodeRecord{id} payload)) := rfl\n" ++
      simpScope ++ s!"theorem optional_record_match{id} " ++ "{α : Type} " ++
      s!"(value : Option {payloadType})\n" ++
      "    (present : Value → Aeneas.Std.Result α) (absent : Unit → Aeneas.Std.Result α) :\n" ++
      s!"  evalOptionalRecord {id} {fields} (some (encodeOptionRecord{id} value)) present absent =\n" ++
      s!"  Option.rec (motive := fun _ => Aeneas.Std.Result α) (absent ()) (fun payload => present (encodeRecord{id} payload)) value := by\n" ++
      finish ++ s!"#print axioms optional_record_match{id}\n" ++ (if nested then "end\n" else "")
  return code

private def flatPayloadDecoder (records : Array RecordInfo) (id : Nat) (payload : String) : IO String := do
  let (pattern,value) ← decodePattern records (.record id) "p"
  let ty := typeName records (.record id)
  return s!"def {payload} : Value → Option {ty}\n  | {pattern} => some {value}\n  | _ => none\n" ++
      s!"theorem {payload}_roundtrip (value : {ty}) : {payload} (encodeRecord{id} value) = some value := by cases value; rfl\n" ++
      s!"theorem {payload}_sound (value : Value) (row : {ty}) (decoded : {payload} value = some row) : encodeRecord{id} row = value := by\n" ++
      s!"  scalar_decoder_sound value decoded {payload}\n"

private def resultPayloadDecoders (records : Array RecordInfo) : IO String := do
  let mut code := ""
  for id in [:records.size] do
    let payload := s!"decodeResultPayload{id}"
    code := code ++ (← flatPayloadDecoder records id payload) ++
      s!"#print axioms {payload}_roundtrip\n#print axioms {payload}_sound\n"
  return code

private def optionalRecordDecoderDefinitions (records : Array RecordInfo) (ids : List Nat) : IO String := do
  let mut code := ""
  for id in ids do
    let payload := s!"decodeOptionalPayload{id}"
    let optional := optionalRecordDecoderName id
    let ty := typeName records (.record id)
    code := code ++ (← flatPayloadDecoder records id payload) ++
      s!"def {optional} : Value → Option (Option {ty}) := AeneasPrivateDecoders.decodeOptionalRecord {id} {payload}\n" ++
      s!"theorem {optional}_roundtrip (value : Option {ty}) : {optional} (encodeOptionRecord{id} value) = some value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_roundtrip {id} encodeRecord{id} {payload} {payload}_roundtrip value\n" ++
      s!"theorem {optional}_sound (value : Value) (item : Option {ty}) (decoded : {optional} value = some item) : encodeOptionRecord{id} item = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_sound {id} encodeRecord{id} {payload} {payload}_sound value item decoded\n" ++
      s!"#print axioms {optional}_roundtrip\n#print axioms {optional}_sound\n"
  return code

private def enumCodecDefinitions (enums : Array EnumInfo) (literalTags : Bool := false) : String := Id.run do
  let mut code := ""
  for id in [:enums.size] do
    let info := enums[id]!
    code := code ++ s!"abbrev EnumType{id} := _root_.{info.declName}\n" ++
      s!"def encodeEnum{id} (value : EnumType{id}) : Value := Value.enumeration {id} " ++
      s!"(@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value)\n" ++
      s!"def readEnum{id} (value : EnumType{id}) : U32 := " ++
      s!"@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value\n" ++
      s!"theorem enum_tag{id} (value : EnumType{id}) : evalEnumTag {id} (encodeEnum{id} value) = some (Value.uint (readEnum{id} value)) := by simp [evalEnumTag, encodeEnum{id}, readEnum{id}]\n" ++
      (if literalTags then
        s!"theorem enum_tag_literal{id} (tag : U32) : evalEnumTag {id} (Value.enumeration {id} tag) = some (Value.uint tag) := by simp [evalEnumTag]\n"
      else "")
    for index in [:info.constructors.size] do
      let (constructor,tag) := info.constructors[index]!
      code := code ++ s!"def enumSource{id}_{tag} : EnumType{id} := _root_.{constructor}\n" ++
        s!"theorem enum_observe{id}_{index} : encodeEnum{id} _root_.{constructor} = Value.enumeration {id} (U32.ofNatCore {tag} (by decide)) := by rfl\n" ++
        s!"#print axioms enum_observe{id}_{index}\n"
  return code
private def enumResultCodecDefinitions (enums : Array EnumInfo) : String :=
  String.join (enums.toList.zipIdx.map fun (info,id) =>
    let tags := info.constructors.toList.map Prod.snd
    s!"def encodeEnumResult{id} : Aeneas.Std.core.result.Result EnumType{id} Unit → Value := " ++
    s!"AeneasScalar.encodeEnumResult {id} (@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer})\n" ++
    s!"theorem encodeEnumOk{id} (value : EnumType{id}) : encodeEnumResult{id} (.Ok value) = " ++
    s!"(match encodeEnum{id} value with | .enumeration _ tag => Value.enumResult {id} (some tag) | _ => Value.enumResult {id} none) := rfl\n" ++
    s!"theorem encodeEnumErr{id} (value : Unit) : encodeEnumResult{id} (.Err value) = Value.enumResult {id} none := rfl\n" ++
    s!"theorem enum_result_match{id} (value : Aeneas.Std.core.result.Result EnumType{id} Unit) " ++
    "(yes : Value → Aeneas.Std.Result Value) (no : Unit → Aeneas.Std.Result Value) :\n" ++
    s!"  evalEnumResult {id} {repr tags} (some (encodeEnumResult{id} value)) yes no =\n" ++
    s!"  value.casesOn (fun payload => yes (encodeEnum{id} payload)) (fun _ => no ()) := by\n" ++
    "  cases value with\n  | Ok payload => cases payload <;> rfl\n  | Err error => cases error; rfl\n" ++
    s!"#print axioms enum_result_match{id}\n")

private def enumMatchDefinitions (enums : Array EnumInfo) : String :=
  String.join (enums.toList.zipIdx.map fun (info,id) =>
    let arms := (List.range info.constructors.size).map (fun i => s!"arm{i}")
    let args := String.intercalate " " arms
    let table := info.constructors.toList.zip arms |>.map fun ((_, tag), arm) => s!"({tag}, {arm})"
    let recursor := s!"_root_.{info.declName}.rec"
    let effect := "Aeneas.Std.Result"
    s!"theorem enum_match{id} (value : EnumType{id}) ({args} : Unit → {effect} Value) :\n" ++
    s!"  evalEnumMatch {id} (some (encodeEnum{id} value)) [" ++ String.intercalate ", " table ++ "] =\n" ++
    s!"  {recursor} (motive := fun _ => {effect} Value) " ++
      String.intercalate " " (arms.map (fun arm => s!"({arm} ())")) ++ " value := by cases value <;> rfl\n" ++
    s!"#print axioms enum_match{id}\n" ++
    s!"theorem bind_enum_match{id} " ++ "{α β : Type} " ++
    s!"(value : EnumType{id}) ({args} : {effect} α) (next : α → {effect} β) :\n" ++
    s!"  Aeneas.Std.bind ({recursor} (motive := fun _ => {effect} α) {args} value) next =\n" ++
    s!"  {recursor} (motive := fun _ => {effect} β) " ++
      String.intercalate " " (arms.map (fun arm => s!"(Aeneas.Std.bind {arm} next)")) ++ " value := by cases value <;> rfl\n")

private def privateEnumDefinitions (enums : Array EnumInfo) (decoded : List Nat) : String := Id.run do
  let mut code := ""
  for id in decoded do
    let info := enums[id]!
    let label := enumDecoderName id
    let table := label ++ "Table"
    let rows := info.constructors.toList.map fun (ctor,tag) =>
      s!"(U32.ofNatCore {tag} (by decide), _root_.{ctor})"
    let indices := List.range rows.length
    code := code ++ s!"def {table} : List (U32 × EnumType{id}) := [" ++ String.intercalate "," rows ++ "]\n" ++
      s!"def {label} : Value → Option EnumType{id} := AeneasPrivateDecoders.decodeEnum {id} {table}\n" ++
      String.join (info.constructors.toList.zipIdx.map fun ((ctor, tag), index) =>
        s!"theorem {enumLiteralDecoderName id index} : {label} (Value.enumeration {id} " ++
        s!"(U32.ofNatCore {tag} (by decide))) = some _root_.{ctor} := by rfl\n") ++
      s!"theorem {label}_roundtrip (item : EnumType{id}) :\n  {label} (encodeEnum{id} item) = some item := by\n  cases item\n" ++
      String.join (indices.map fun i =>
        s!"  · rw [enum_observe{id}_{i}]\n    exact {enumLiteralDecoderName id i}\n") ++
      s!"theorem {label}_sound (value : Value) (item : EnumType{id}) (decoded : {label} value = some item) :\n" ++
      s!"  encodeEnum{id} item = value := by\n  apply AeneasPrivateDecoders.decodeEnum_sound {id} {table} encodeEnum{id} _ value item decoded\n" ++
      s!"  intro row member\n  simp only [{table}, List.mem_cons, List.not_mem_nil, or_false] at member\n" ++
      "  rcases member with " ++ String.intercalate " | " (indices.map (fun _ => "rfl")) ++ "\n" ++
      String.join (indices.map fun i => s!"  · exact enum_observe{id}_{i}\n") ++
      s!"#print axioms {label}_roundtrip\n#print axioms {label}_sound\n"
  return code

private def enumLayoutTerms (enums : Array EnumInfo) : String :=
  "[" ++ String.intercalate "," (enums.toList.map (fun info =>
    "(" ++ reprStr info.declName.toString ++ ",[" ++
      String.intercalate "," (info.constructors.toList.map (fun row => toString row.2)) ++ "])")) ++ "]"

private def layoutTerms (records : Array RecordInfo) : String :=
  "[" ++ String.intercalate "," (records.toList.map (fun r => "(" ++ reprStr r.declName.toString ++ ",[" ++
    String.intercalate "," (r.fields.toList.map (fun f => "(" ++ reprStr f.label ++ "," ++ typeTerm f.ty ++ ")")) ++ "])")) ++ "]"

private partial def hasProduct (records : Array RecordInfo) (ty : Scalar) (fuel := 257) : Bool :=
  if fuel == 0 then true else
  match ty with
  | .record id => records[id]!.product || records[id]!.fields.any (fun field => hasProduct records field.ty (fuel-1))
  | .vector (.record id) => hasProduct records (.record id) (fuel-1)
  | _ => false

private partial def needsZeroCases (records : Array RecordInfo) (ty : Scalar) (fuel := 256) : Bool :=
  if fuel == 0 then false else match ty with
  | .record id => records[id]!.fields.isEmpty || records[id]!.fields.any (fun f => needsZeroCases records f.ty (fuel-1))
  | _ => false
private partial def calleeProof (records : Array RecordInfo) (bindings : List (Scalar × String))
    (indent := 2) (finish := "rfl\n") : String :=
  let pad := String.ofList (List.replicate indent ' ')
  match bindings with
  | [] => pad ++ finish
  | (ty,stem) :: rest =>
    if !needsZeroCases records ty then calleeProof records rest indent finish else
    match ty with
    | .record id =>
      let record := records[id]!
      if record.fields.isEmpty then pad ++ "cases " ++ stem ++ "\n" ++ calleeProof records rest indent finish else
      let fields := record.fields.toList.zipIdx.map (fun (field,index) => (field.ty,s!"{stem}f{index}"))
      pad ++ "cases " ++ stem ++ " with\n" ++ pad ++ "| " ++ record.ctor.getString! ++ " " ++
        String.intercalate " " (fields.map Prod.snd) ++ " =>\n" ++ calleeProof records (fields ++ rest) (indent+2) finish
    | _ => calleeProof records rest indent finish

private def privateVectorDefinitions (records : Array RecordInfo) (elements : List VectorElement)
    (expanded hosted : Bool) (optional : List VectorElement) : IO String := do
  let mut code := ""
  for element in elements do
    let ty := elementScalar element
    let label := vectorDecoderName element
    let checkedElement := label ++ "Element"
    let (pattern, value) ← decodePattern records ty "item"
    let encoder := elementValueCtor element
    let elementType := typeName records ty
    let vectorType := typeName records (.vector element)
    let term := elementTerm element
    code := code ++
      s!"def {checkedElement} : Value → Option {elementType}\n  | {pattern} => some {value}\n  | _ => none\n" ++
      s!"theorem {checkedElement}_roundtrip (item : {elementType}) :\n  {checkedElement} ({encoder} item) = some item := by\n" ++
        calleeProof records [(ty,"item")] ++
      s!"theorem {checkedElement}_sound (value : Value) (item : {elementType}) (decoded : {checkedElement} value = some item) :\n" ++
      s!"  {encoder} item = value := by\n  scalar_decoder_sound value decoded {checkedElement}\n" ++
      s!"def {label} : Value → Option {vectorType} := AeneasPrivateDecoders.decodeVector {term} {checkedElement}\n" ++
      s!"theorem {label}_roundtrip (vec : {vectorType}) :\n  {label} (encodeVector {term} {encoder} vec) = some vec :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_roundtrip {term} {encoder} {checkedElement} {checkedElement}_roundtrip vec\n" ++
      s!"theorem {label}_sound (value : Value) (vec : {vectorType}) (decoded : {label} value = some vec) :\n" ++
      s!"  encodeVector {term} {encoder} vec = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_sound {term} {encoder} {checkedElement} {checkedElement}_sound value vec decoded\n" ++
      s!"#print axioms {label}_roundtrip\n#print axioms {label}_sound\n"
    if optional.contains element then
      let opt := label ++ "Option"
      let encoded := valueCtor (.option (.vector element))
      code := code ++
        s!"def {opt} : Value → Option (Option {vectorType}) := AeneasPrivateDecoders.decodeMaybe {label}\n" ++
        s!"theorem {opt}_roundtrip (item : Option {vectorType}) : {opt} ({encoded} item) = some item :=\n" ++
        s!"  AeneasPrivateDecoders.decodeMaybe_roundtrip (encodeVector {term} {encoder}) {label} {label}_roundtrip item\n" ++
        s!"theorem {opt}_sound (value : Value) (item : Option {vectorType}) (decoded : {opt} value = some item) :\n" ++
        s!"  {encoded} item = value :=\n" ++
        s!"  AeneasPrivateDecoders.decodeMaybe_sound (encodeVector {term} {encoder}) {label} {label}_sound value item decoded\n" ++
        s!"#print axioms {opt}_roundtrip\n#print axioms {opt}_sound\n"
    if hosted then
      code := code ++ s!"theorem {label}_empty : {label} (.vector {term} []) = some (Aeneas.Std.alloc.vec.Vec.new {elementType}) := by\n" ++
        s!"  rw [← AeneasScalar.encodeVector_new {term} {encoder}]\n" ++
        s!"  exact {label}_roundtrip (Aeneas.Std.alloc.vec.Vec.new {elementType})\n"
    if expanded then
      code := code ++ s!"theorem {label}_roundtrip_mapped (vec : {vectorType}) :\n" ++
        s!"  {label} (Value.vector {term} (vec.val.map {encoder})) = some vec :=\n" ++
        s!"  {label}_roundtrip vec\n"
  return code

-- Each encoder application is checked against its literal bytes once. Parent
-- witnesses rewrite child equalities instead of normalizing their IR again.
private structure EncodingState where
  next : Nat := 0
  code : String := ""
private def longStrLiteralProof (text : String) : String := Id.run do
  let chars := text.toList.toArray
  let chunkSize := 32
  let chunks := (List.range ((chars.size + chunkSize - 1) / chunkSize)).map fun n =>
    String.ofList (chars.extract (n * chunkSize) ((n + 1) * chunkSize)).toList
  let parts := "[" ++ String.intercalate "," (chunks.map quotedLiteral) ++ "]"
  let mut lemmas := []
  let mut proof := "by\n  have textParts : " ++ quotedLiteral text ++ " = String.join " ++ parts ++
    " := by decide +kernel\n"
  for (chunk, index) in chunks.eraseDups.zipIdx do
    let lemmaName := s!"literalPart{index}"
    let body := String.intercalate "," (chunk.toByteArray.toList.map (fun byte => toString byte.toNat))
    proof := proof ++ "  have " ++ lemmaName ++ " : utf8DecimalBody " ++ quotedLiteral chunk ++ " = " ++
      quotedLiteral body ++ " := by decide +kernel\n"
    lemmas := lemmaName :: lemmas
  return proof ++ "  have joined := utf8DecimalBody_join " ++ parts ++ " (by decide +kernel)\n" ++
    "  rw [encodeExpr_strLiteral_bytes, textParts]\n  byte_node encodeStrLiteral_body [" ++
    String.intercalate "," ("joined" :: lemmas.reverse) ++ "]\n"

private def byteWitness (lhs bytes rule : String) (children : List String)
    (literalProof : Option String := none) : StateM EncodingState String := do
  let currentState : EncodingState ← get
  let witnessName := s!"bytes_chunk{currentState.next}"
  let proofText := literalProof.getD <| match rule with
    | "" => "by rfl\n"
    | "encodeExpr_strLiteral_bytes" => "by\n  rw [encodeExpr_strLiteral_bytes]\n  decide +kernel\n"
    | _ => "by\n  byte_node " ++ rule ++ " [" ++ String.intercalate "," children ++ "]\n"
  set ({ next := currentState.next+1, code := currentState.code ++ s!"theorem {witnessName} : {lhs} = {stringTerm bytes} := {proofText}" } : EncodingState)
  return witnessName
private partial def bytesExpr (e : ScalarExpr) : StateM EncodingState String := do
  let (rule, children) ← match e with
    | .equal a b => pure ("encodeExpr_equal_bytes", [← bytesExpr a, ← bytesExpr b])
    | .different a b => pure ("encodeExpr_different_bytes", [← bytesExpr a, ← bytesExpr b])
    | .less a b => pure ("encodeExpr_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeExpr_greater_bytes", [← bytesExpr a, ← bytesExpr b])
    | .lessEqual a b => pure ("encodeExpr_lessEqual_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greaterEqual a b => pure ("encodeExpr_greaterEqual_bytes", [← bytesExpr a, ← bytesExpr b])
    | .cast _ value => pure ("encodeExpr_cast_bytes", [← bytesExpr value])
    | .byteSliceLength slice => pure ("encodeExpr_byteSliceLength_bytes", [← bytesExpr slice])
    | .vectorLength _ vector => pure ("encodeExpr_vectorLength_bytes", [← bytesExpr vector])
    | .optionalU32Some value => pure ("encodeExpr_optionalU32Some_bytes", [← bytesExpr value])
    | .optionalRecordSome _ _ value => pure ("encodeExpr_optionalRecordSome_bytes", [← bytesExpr value])
    | .enumResultOk _ value => pure ("encodeExpr_enumResultOk_bytes", [← bytesExpr value])
    | .enumTag _ value => pure ("encodeExpr_enumTag_bytes", [← bytesExpr value])
    | .strLiteral .. => pure ("encodeExpr_strLiteral_bytes", [])
    | .not a => pure ("encodeExpr_not_bytes", [← bytesExpr a])
    | .field _ _ base => pure ("encodeExpr_field_bytes", [← bytesExpr base])
    | .record _ fields => pure ("encodeExpr_record_bytes", ← fields.mapM bytesExpr)
    | .some value => pure ("encodeExpr_some_bytes", [← bytesExpr value])
    | .resultOk _ value => pure ("encodeExpr_resultOk_bytes", [← bytesExpr value])
    | .resultErr _ value => pure ("encodeExpr_resultErr_bytes", [← bytesExpr value])
    | .word _ a b => pure ("encodeExpr_word_bytes", [← bytesExpr a, ← bytesExpr b])
    | .wrap _ a b => pure ("encodeExpr_wrap_bytes", [← bytesExpr a, ← bytesExpr b])
    | .complement a => pure ("encodeExpr_complement_bytes", [← bytesExpr a])
    | .longCmp _ a b => pure ("encodeExpr_longCmp_bytes", [← bytesExpr a, ← bytesExpr b])
    | _ => pure ("", [])
  let literalProof := match e with
    | .strLiteral text _ => if compactLiteral text then some (longStrLiteralProof text) else none
    | _ => none
  byteWitness ("encodeExpr " ++ termExpr e) (encodeExpr e) rule children literalProof
private def bytesCondition (condition : Condition) : StateM EncodingState String := do
  let (rule,children) ← match condition with
    | .atom e => pure ("encodeCondition_atom_bytes", [← bytesExpr e])
    | .less a b => pure ("encodeCondition_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeCondition_greater_bytes", [← bytesExpr a, ← bytesExpr b])
  byteWitness ("encodeCondition " ++ termCondition condition) (encodeCondition condition) rule children
mutual
private partial def bytesTree (tree : Tree) : StateM EncodingState String := do
  let (rule,children) ← match tree with
    | .ret e => pure ("encode_ret_bytes", [← bytesExpr e])
    | .add a b => pure ("encode_add_bytes", [← bytesExpr a, ← bytesExpr b])
    | .sub a b => pure ("encode_sub_bytes", [← bytesExpr a, ← bytesExpr b])
    | .div a b => pure ("encode_div_bytes", [← bytesExpr a, ← bytesExpr b])
    | .rem a b => pure ("encode_rem_bytes", [← bytesExpr a, ← bytesExpr b])
    | .mul a b => pure ("encode_mul_bytes", [← bytesExpr a, ← bytesExpr b])
    | .vectorIndex _ vector index => pure ("encode_vectorIndex_bytes", [← bytesExpr vector, ← bytesExpr index])
    | .vectorRemoveFront _ _ vector => pure ("encode_vectorRemoveFront_bytes", [← bytesExpr vector])
    | .vectorAppend _ vector value => pure ("encode_vectorAppend_bytes", [← bytesExpr vector, ← bytesExpr value])
    | .text _ operand => pure ("encode_text_bytes", [← bytesExpr operand])
    | .wordArrayGet values index =>
      pure ("encode_wordArrayGet_bytes", (← values.mapM bytesExpr) ++ [← bytesExpr index])
    | .byteSliceGet slice index => pure ("encode_byteSliceGet_bytes", [← bytesExpr slice, ← bytesExpr index])
    | .branch condition yes no => pure ("encode_branch_bytes", [← bytesCondition condition, ← bytesTree yes, ← bytesTree no])
    | .matchEnum _ subject arms =>
      pure ("encode_matchEnum_bytes", [← bytesExpr subject, ← bytesEnumArms arms])
    | .matchEnumResult _ _ subject ok err =>
      pure ("encode_matchEnumResult_bytes", [← bytesExpr subject, ← bytesTree ok, ← bytesTree err])
    | .matchOptionalU32 subject present absent =>
      pure ("encode_matchOptionalU32_bytes", [← bytesExpr subject, ← bytesTree present, ← bytesTree absent])
    | .matchOptionalRecord _ _ subject present absent =>
      pure ("encode_matchOptionalRecord_bytes", [← bytesExpr subject, ← bytesTree present, ← bytesTree absent])
    | .bind _ value body => pure ("encode_bind_bytes", [← bytesTree value, ← bytesTree body])
    | .call _ arguments => pure ("encode_call_bytes", ← arguments.mapM bytesExpr)
    | .loop _ _ initial body => pure ("encode_loop_bytes", (← initial.mapM bytesExpr) ++ [← bytesStep body])
    | .matchOption subject no yes => pure ("encode_matchOption_bytes", [← bytesExpr subject, ← bytesTree no, ← bytesTree yes])
    | .matchResult subject ok err => pure ("encode_matchResult_bytes", [← bytesExpr subject, ← bytesTree ok, ← bytesTree err])
    | .shift _ a b => pure ("encode_shift_bytes", [← bytesExpr a, ← bytesExpr b])
    | .byteArith _ a b => pure ("encode_byteArith_bytes", [← bytesExpr a, ← bytesExpr b])
    | .longArith _ a b => pure ("encode_longArith_bytes", [← bytesExpr a, ← bytesExpr b])
    | _ => pure ("", [])
  byteWitness ("encode " ++ term tree) (encode tree) rule children

private partial def bytesStep (step : LoopStep) : StateM EncodingState String := do
  let (rule,children) ← match step with
    | .cont values => pure ("encodeStep_cont_bytes", ← values.mapM bytesExpr)
    | .done value => pure ("encodeStep_done_bytes", [← bytesExpr value])
    | .branch condition yes no => pure ("encodeStep_branch_bytes", [← bytesCondition condition, ← bytesStep yes, ← bytesStep no])
    | .matchOptionalRecord _ _ subject present absent =>
      pure ("encodeStep_matchOptionalRecord_bytes", [← bytesExpr subject, ← bytesStep present, ← bytesStep absent])
    | .bind _ value body => pure ("encodeStep_bind_bytes", [← bytesTree value, ← bytesStep body])
    | _ => pure ("", [])
  byteWitness ("encodeStep " ++ termStep step) (encodeStep step) rule children

private partial def bytesEnumArms (arms : List (Nat × Tree)) : StateM EncodingState String := do
  let (rule, children) ← match arms with
    | [] => pure ("", [])
    | (_, arm) :: rest => pure ("encodeEnumArms_cons_bytes", [← bytesTree arm, ← bytesEnumArms rest])
  byteWitness ("encodeEnumArms [" ++ String.intercalate "," (termEnumArms arms) ++ "]")
    (encodeEnumArms arms) rule children
end

-- These strings are untrusted proof proposals. Only the separately checked
-- certificate admits a document; reification or successful printing is not a
-- source-equivalence argument.
private def SourceLoopShape.typeText (records : Array RecordInfo) : SourceLoopShape → String
  | .leaf _ ty => typeName records ty
  | .pair _ left right => "(" ++ left.typeText records ++ " × " ++ right.typeText records ++ ")"
private def SourceLoopShape.packText (shape : SourceLoopShape) (values : List String)
    (offset := 0) : String × Nat :=
  match shape with
  | .leaf _ _ => (values[offset]!, offset+1)
  | .pair _ left right =>
    let (a, offset) := left.packText values offset
    let (b, offset) := right.packText values offset
    ("(" ++ a ++ "," ++ b ++ ")", offset)
private partial def sourceOperand (records : Array RecordInfo) (params locals : List String) : ScalarExpr → String
  | .unit => "()"
  | .vectorEmpty element => "(Aeneas.Std.alloc.vec.Vec.new " ++ typeName records (elementScalar element) ++ ")"
  | .enumLiteral id tag => s!"enumSource{id}_{tag.val}"
  | .enumTag id value => s!"(readEnum{id} {sourceOperand records params locals value})"
  | .optionalU32None => "(none : Option U32)"
  | .optionalU32Some value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .optionalRecordNone id => "(none : " ++ typeName records (.optionalRecord id) ++ ")"
  | .optionalRecordSome _ _ value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .enumResultOk id value => "(Aeneas.Std.core.result.Result.Ok " ++
      sourceOperand records params locals value ++ " : " ++ typeName records (.enumResult id) ++ ")"
  | .enumResultErr id => "(Aeneas.Std.core.result.Result.Err () : " ++ typeName records (.enumResult id) ++ ")"
  | .param i => params[i]!
  | .local i => locals[i]!
  | .literal n => s!"({n.val}#u32)"
  | .signedLiteral n _ => s!"(({n})#i32)"
  | .byteLiteral n => s!"({n.val}#u8)"
  | .byteSliceLength slice => "(Aeneas.Std.Slice.len " ++ sourceOperand records params locals slice ++ ")"
  | .vectorLength _ vector => "(Aeneas.Std.alloc.vec.Vec.len " ++ sourceOperand records params locals vector ++ ")"
  | .cast target value => "(Aeneas.Std.UScalar.cast " ++ (match target with | .u8 => ".U8" | .u32 => ".U32" | .usize => ".Usize" | _ => "unsupported") ++ " " ++ sourceOperand records params locals value ++ ")"
  | .boolean b => if b then "true" else "false"
  | .equal a b => "(" ++ sourceOperand records params locals a ++ " == " ++ sourceOperand records params locals b ++ ")"
  | .different a b => "(" ++ sourceOperand records params locals a ++ " != " ++ sourceOperand records params locals b ++ ")"
  | .less a b => "(decide (" ++ sourceOperand records params locals a ++ " < " ++ sourceOperand records params locals b ++ "))"
  | .greater a b => "(decide (" ++ sourceOperand records params locals a ++ " > " ++ sourceOperand records params locals b ++ "))"
  | .lessEqual a b => "(decide (" ++ sourceOperand records params locals a ++ " ≤ " ++ sourceOperand records params locals b ++ "))"
  | .greaterEqual a b => "(decide (" ++ sourceOperand records params locals a ++ " ≥ " ++ sourceOperand records params locals b ++ "))"
  | .not value => "(!" ++ sourceOperand records params locals value ++ ")"
  | .record id fields => "(_root_." ++ records[id]!.ctor.toString ++ " " ++
      String.intercalate " " (fields.map (sourceOperand records params locals)) ++ ")"
  | .field id index base => "(_root_." ++ records[id]!.fields[index]!.projection.toString ++ " " ++ sourceOperand records params locals base ++ ")"
  | .none _ => "none"
  | .some value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .resultOk _ value => "(Aeneas.Std.core.result.Result.Ok " ++ sourceOperand records params locals value ++ ")"
  | .resultErr _ value => "(Aeneas.Std.core.result.Result.Err " ++ sourceOperand records params locals value ++ ")"
  | .word op a b => "(" ++ sourceOperand records params locals a ++ " " ++ wordOpSource op ++ " " ++
      sourceOperand records params locals b ++ ")"
  | .wrap op a b => "(Aeneas.Std.core.num.U32." ++ op.tag ++ " " ++ sourceOperand records params locals a ++ " " ++
      sourceOperand records params locals b ++ ")"
  | .complement a => "(~~~" ++ sourceOperand records params locals a ++ ")"
  | .longLiteral n => s!"({n.val}#u64)"
  | .longCmp op a b => "(decide (" ++ sourceOperand records params locals a ++
      (match op with | .lt => " < " | .gt => " > " | .le => " ≤ " | .ge => " ≥ ") ++
      sourceOperand records params locals b ++ "))"
  | .strLiteral text _ => "(Aeneas.Std.toStr " ++ strLiteralArguments text ++ ")"

private def loopProofText (records : Array RecordInfo) (index : Nat) (parameters : List Scalar)
    (program source equation : String) (loopInfo : SourceLoopProof) (plan : ParameterPlan)
    (simps : List String) : IO String := do
  let suffix := toString index
  let stateName := "loopState" ++ suffix
  let sourceName := "loopSource" ++ suffix
  let decoder := "loopDecode" ++ suffix
  let names := parameters.zipIdx.map (fun (_,i) => s!"p{i}")
  let binders := parameters.zip names |>.map (fun (ty,stem) => s!"({stem} : {typeName records ty})")
  let binderText := String.intercalate " " binders
  let values := parameters.zip names |>.map (fun (ty,stem) => valueCtor ty ++ " " ++ stem)
  let params := "[" ++ String.intercalate "," values ++ "]"
  let locals := loopInfo.shape.types.zipIdx.map (fun (_,i) => s!"s{i}")
  let pattern := (loopInfo.shape.packText locals).1
  let stateType := loopInfo.shape.typeText records
  let packed := "[" ++ String.intercalate "," (loopInfo.shape.types.zip locals |>.map (fun (ty,stem) => valueCtor ty ++ " " ++ stem)) ++ "]"
  let sourceNames := names.map ("_" ++ ·)
  let sourceBinders := parameters.zip sourceNames |>.map (fun (ty,stem) => s!"({stem} : {typeName records ty})")
  let args := loopInfo.arguments.map (sourceOperand records sourceNames locals)
  let callback := sourceName ++ " " ++ String.intercalate " " names
  let initial := (loopInfo.shape.packText (loopInfo.initial.map (sourceOperand records names []))).1
  let encode := valueCtor loopInfo.result
  let decoded := plan.checks.foldr (fun check rest =>
    s!"(match {check.source} with | some {check.binder} => {rest} | none => none)") ("some " ++ plan.source)
  let finish := if plan.checks.isEmpty then "rfl\n" else
    "simp only [" ++ String.intercalate "," (decoder :: aggregateRoundtripRules [plan]) ++ "]\n"
  let soundRules := (plan.recordCodecs.map (fun id => s!"encodeRecord{id}")) ++
    (plan.checks.map (fun check => check.decoder ++ "_sound")).eraseDups
  let sound := if plan.checks.isEmpty then
      match loopInfo.result with
      | .record _ => "  scalar_decoder_sound value decoded " ++ decoder ++ "\n"
      | _ => "  cases value <;> simp_all [" ++ decoder ++ "]\n"
    else
      s!"  scalar_composite_decoder_sound value decoded {decoder} {plan.checks.length+1} [" ++
        String.intercalate "," soundRules ++ "]\n"
  let step := termStep loopInfo.step
  -- Binding patterns already pass every value to the checked decoder.
  let unmatched := if plan.patternIsBinding then "" else "  | _ => none\n"
  let definitions :=
    s!"def {stateName} (state : {stateType}) : List Value :=\n  match state with | {pattern} => {packed}\n" ++
    s!"noncomputable def {sourceName} " ++ String.intercalate " " sourceBinders ++ s!" : {stateType} → Result (ControlFlow {stateType} {typeName records loopInfo.result}) :=\n  fun {pattern} => _root_.{loopInfo.helper} " ++ String.intercalate " " args ++ "\n" ++
    s!"def {decoder} : Value → Option {typeName records loopInfo.result}\n  | {plan.pattern} => {decoded}\n" ++ unmatched ++
    s!"theorem {decoder}_roundtrip (value : {typeName records loopInfo.result}) : {decoder} ({encode} value) = some value := by\n" ++
      calleeProof records [(loopInfo.result,"value")] (finish := finish) ++
    s!"theorem {decoder}_sound (value : Value) (result : {typeName records loopInfo.result}) (decoded : {decoder} value = some result) : {encode} result = value := by\n" ++ sound ++
      (if plan.checks.isEmpty then "" else s!"#print axioms {decoder}_roundtrip\n#print axioms {decoder}_sound\n")
  let matcherCode := if loopInfo.matchers.isEmpty then "" else
    "  simp only [" ++ sourceName ++ "]\n  scalar_expand_matchers _root_." ++ loopInfo.helper.toString ++ "\n"
  let stepProof := s!"theorem loopStep_eq{index} {binderText} : ∀ current,\n" ++
    s!"  evalStepCalls calls {params} ([] ++ {stateName} current) {step} =\n" ++
    s!"    Aeneas.Std.bind ({callback} current) (fun outcome => .ok (AeneasLoopResult.mapControl {stateName} {encode} outcome)) := by\n" ++
    "  rintro " ++ (pattern.replace "(" "⟨" |>.replace ")" "⟩") ++ "\n" ++ matcherCode ++ "  scalar_finish [" ++
      String.intercalate "," ([stateName,sourceName,"_root_." ++ loopInfo.equation.toString,"evalStepCalls",
        "AeneasLoopResult.mapControl","Aeneas.Std.bind_assoc"] ++ simps) ++ "]\n"
  let proof := s!"theorem source_eq{index} {binderText} :\n  evalCalls calls {params} [] {program} =\n" ++
    s!"    (do return {encode} (← {source})) := by\n" ++
    "  conv_rhs => rw [_root_." ++ equation ++ "]\n" ++
    s!"  change evalCalls calls {params} [] {term (.loop loopInfo.result loopInfo.shape.types loopInfo.initial loopInfo.step)} = AeneasLoopResult.mapResult {encode} (Aeneas.Std.loop ({callback}) {initial})\n" ++
    s!"  exact AeneasFunctionalLoops.loop_source calls {params} [] {typeTerm loopInfo.result} [" ++
      String.intercalate "," (loopInfo.shape.types.map typeTerm) ++ "] [" ++ String.intercalate "," (loopInfo.initial.map termExpr) ++ "] " ++ step ++
    s!" {stateName} {encode} {decoder} {decoder}_roundtrip {decoder}_sound ({callback}) {initial} (by simp [evalArguments, evalExpr, {stateName}]) (loopStep_eq{index} " ++ String.intercalate " " names ++ ")\n" ++
    s!"#print axioms source_eq{index}\n"
  return definitions ++ stepProof ++ proof

-- Proof construction only; unclosed goals restore state before the original fallback.
private def sourceProofTactic (tree : Tree) (program : String) (simps : List String) (payloadTypes : List String := []) (ordered := false) : String :=
  let fallback := "  scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
  -- Payload enums (and records holding them) are split by constructor,
  -- for parameters first and then under each shared source bind.
  if !payloadTypes.isEmpty then
    "  scalar_payload_finish [" ++ String.intercalate "," payloadTypes ++ "] [" ++ String.intercalate "," simps ++ "]\n" else
  -- `Ord::min`/`max`/`clamp` test the same order as the tree with other operands.
  if ordered then "  scalar_order_finish [" ++ String.intercalate "," simps ++ "]\n" else
  -- Source matches on options are split under the shared source bind.
  if hasOptionMatch tree then "  scalar_option_finish [" ++ String.intercalate "," simps ++ "]\n" else
  -- Source matches on results are split the same way.
  if hasResultMatch tree then "  scalar_result_finish [" ++ String.intercalate "," simps ++ "]\n" else
  match tree with
  | .ret _ => "  scalar_return_finish [" ++ program ++ "] [" ++ String.intercalate "," simps ++ "]\n"
  | _ => fallback

-- A proof-only envelope intentionally lies outside the Rust emitter's
-- Document schema. Its payload is the existing closed functional IR.
private def privateResultPrefix : String := "{\"private_aeneas_result\":"

-- Keep names separate from heterogeneous argument decoding. Their small
-- dispatch equalities can be used without unfolding any sibling decoder.
private def callDecoder (definition : String) (index : Nat) (callee : String)
    (parameters : List ParameterPlan) (result : Scalar) : String :=
  let patterns := String.intercalate "," (parameters.map (·.pattern))
  let arguments := String.intercalate " " (parameters.map (·.source))
  let checks := (parameters.flatMap (·.checks)).map DecodeCheck.binding
  let unpack := if checks.isEmpty then " " else "\n    " ++ String.intercalate "\n    " checks ++ "\n    "
  definition ++ s!" callDecoder{index} : CallResolver\n  | " ++ reprStr callee ++
    ", [" ++ patterns ++ "] => do" ++ unpack ++
    "return " ++ valueCtor result ++ " (← _root_." ++ callee ++ " " ++ arguments ++ ")\n" ++
    "  | _, _ => .fail .undef\n"

private def callDispatch (definition : String) (names : List String) : String :=
  "private def callNames : List String := [" ++ String.intercalate "," (names.map reprStr) ++ "]\n" ++
    "private " ++ definition ++ " callDecoders : Array CallResolver := #[" ++
    String.intercalate "," ((List.range names.length).map (fun index => s!"callDecoder{index}")) ++ "]\n" ++
    definition ++ " calls : CallResolver := fun calleeKey arguments =>\n" ++
    "  match (callNames.findIdx? (· == calleeKey)).bind (fun index => callDecoders[index]?) with\n" ++
    "  | some decode => decode calleeKey arguments\n  | none => .fail .undef\n" ++
    String.join (names.zipIdx.map fun (calleeName, index) =>
      s!"theorem calls_lookup{index} (args : List Value) : calls " ++ reprStr calleeName ++
      s!" args = callDecoder{index} " ++ reprStr calleeName ++ " args := by rfl\n")

private def exportClosed (moduleText rootsText output certificate reference : String) (nominals : Array Name := #[]) (sourceEnv : Option Environment := none)
    (sourceTarget : Option AeneasSourceTarget.Header := none) (borrowedText := false)
    (vectorAppend := false) (privateProductResults := false) (privateVectors := false)
    (privateEnums := false) (privateOptionalU32 := false) (privateVectorLength := false)
    (privateEnumResult := false) (privateEnumMatch := false) (privateStrLiterals := false)
    (privateOptionalRecord := false) (privateOptionalU32Match := false) (privateVectorIndex := false)
    (privateNestedOptionalRecord := false)
    (requestedHosts : List RequestedHost := []) (hostWireRecords := false)
    (signedFields := false) (stringChoices := false) (liveIndex := false)
    (liveUpdate := false) (signedCasts := false) (optionValues := false)
    (signedStores := false) (textStores := false) (livePair := false) (optionResults := false) (resultInputs := false)
    (textResults := false) (realReads := false) (frontRemoval := false)
    (scalarEnumMatch := false) (inlineRecordCalls := false) : IO UInt32 := do
  if hostWireRecords && requestedHosts.isEmpty then
    throw (IO.userError "host wire record lowering requires authorized host declarations")
  if !requestedHosts.isEmpty && sourceTarget.isNone then
    throw (IO.userError "functional hosts require 64-bit source target provenance")
  if privateVectorIndex && !privateProductResults then
    throw (IO.userError "private vector index requires --private-product-results")
  let privateVectorIndex := privateVectorIndex || liveIndex
  let privateVectors := privateVectors || liveIndex || liveUpdate
  if privateOptionalU32Match && !(privateOptionalU32 && privateProductResults) then
    throw (IO.userError "private optional u32 matching requires --private-optional-u32 and --private-product-results")
  if privateOptionalRecord && !privateProductResults then
    throw (IO.userError "private optional record requires --private-product-results")
  if privateStrLiterals && !(borrowedText && privateProductResults) then
    throw (IO.userError "private str literals require --borrowed-text and --private-product-results")
  -- `--scalar-enum-match` admits field-less enum matches in a plain scalar unit,
  -- for the compact-control emitter and the generic checker.
  if privateEnumMatch && !privateProductResults && !scalarEnumMatch then
    throw (IO.userError "private enum match requires --private-product-results")
  if privateEnumResult && !privateProductResults then
    throw (IO.userError "private enum result requires --private-product-results")
  if privateVectorLength then
    unless privateProductResults do
      throw (IO.userError "private vector length requires --private-product-results")
    unless sourceTarget.isSome do
      throw (IO.userError "private vector length requires 64-bit source target provenance")
  unless !privateOptionalU32 || privateProductResults do
    throw (IO.userError "private optional u32 requires --private-product-results")
  let privateOptionalRecord := privateOptionalRecord || hostWireRecords
  let privateNestedOptionalRecord := privateNestedOptionalRecord || hostWireRecords
  let roots := rootsText.splitOn ","
  unless validName moduleText && !roots.isEmpty && roots.all validName && roots.eraseDups.length == roots.length do
    throw (IO.userError "invalid/duplicate closed scalar roots")
  let removeName ← if frontRemoval then do
    let [root] := roots | throw (IO.userError "expected one front removal")
    let [ns, _] := root.splitOn "." | throw (IO.userError "expected a root in its original namespace")
    pure (some (ns ++ ".alloc.vec.Vec.remove").toName)
  else pure none
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  if let some remove := removeName then
    let some owner := env.getModuleIdxFor? remove | throw (IO.userError "missing Vec::remove")
    unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
      throw (IO.userError "Vec::remove binding is outside selected source module")
  let (((entries, hosted),state),_,_) ← ((do
    let mut pending := roots
    let mut entries : List ClosedDeclaration := []
    let mut hosted : List HostedSignature := []
    let mut index := 0
    while index < pending.length do
      if pending.length > 256 then throwError "functional function budget exceeded"
      let callee := pending[index]!.toName
      let environment ← getEnv
      let some owner := environment.getModuleIdxFor? callee | throwError "source declaration has no imported owner"
      unless environment.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throwError "callee is outside selected source module: {callee}"
      let info ← getConstInfo callee
      unless info.levelParams.isEmpty || realReads do throwError "polymorphic source declaration"
      let some eqn ← getUnfoldEqnFor? callee (nonRec := true) |
        if privateOptionalRecord then throwError "source has no unfolding theorem: {callee}"
        else throwError "source has no unfolding theorem"
      let theoremInfo ← getConstInfo eqn
      let (body, signatureType) ← if realReads then do
        -- This toolchain elaborates the unresolved F64 name as one implicit
        -- type binder. Instantiate its actual kernel equation. The concrete
        -- element and exact read are also mandatory in the Rust witness.
        unless info.levelParams.length == 1 && theoremInfo.levelParams.length == 1 do
          throwError "expected one implicit F64 type"
        let ty := info.type.instantiateLevelParams info.levelParams [.zero]
        let equation := theoremInfo.type.instantiateLevelParams theoremInfo.levelParams [.zero]
        let fn ← equationBody callee equation 0 [.zero]
        unless ← isDefEq (← inferType fn) ty do throwError "source unfolding signature mismatch"
        let .forallE binder sort rest .implicit := ty.consumeMData
          | throwError "expected one implicit F64 type"
        let .lam _ _ value .implicit := fn.consumeMData
          | throwError "expected implicit F64 equation"
        unless binder == `F64 && sort == mkSort (.succ .zero) do
          throwError "expected one implicit F64 type"
        let arg := mkConst ``UInt64
        pure (value.instantiate1 arg, rest.instantiate1 arg)
      else do
        pure (← equationBody callee theoremInfo.type, info.type)
      unless ← isDefEq (← inferType body) signatureType do throwError "source unfolding signature mismatch"
      let (params,result,tree,loopInfo) ← declarationWithLoops moduleText.toName body signatureType
      let mut matchers := []
      let mut textCalls := []
      for used in body.getUsedConstants do
        if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
        if borrowedText && (← borrowedTextCall used).isSome then
          unless validName used.toString do throwError "invalid borrowed text source name"
          textCalls := textCalls ++ [used]
        -- Unfolded by the source proof like a text alias.
        if (← literalConst? used).isSome && validName used.toString then textCalls := textCalls ++ [used]
        if ordNames.contains used then textCalls := textCalls ++ [used]
      entries := entries ++ [⟨callee.toString, params, result, tree, eqn, matchers, textCalls, loopInfo⟩]
      for dependency in callees tree do
        unless validName dependency do throwError "invalid functional callee callee"
        if let some requested := requestedHosts.find? (·.functionName == dependency) then
          unless hosted.any (fun (calleeText, _, _, _) => calleeText == dependency) do
            let sourceCallee := dependency.toName
            let some hostOwner := environment.getModuleIdxFor? sourceCallee
              | throwError "functional host has no selected source owner"
            unless environment.header.moduleNames[hostOwner.toNat]? == some moduleText.toName do
              throwError "functional host is outside selected source module: {dependency}"
            let .axiomInfo host ← getConstInfo sourceCallee
              | throwError "functional host requires its original opaque declaration: {dependency}"
            unless host.levelParams.isEmpty do throwError "polymorphic functional host"
            let (parameters, result) ← hostedTypes hostWireRecords host.type
            hosted := hosted ++ [(dependency, requested.externalName, parameters, result)]
        else unless pending.contains dependency do
          pending := pending ++ [dependency]
      index := index+1
    unless hosted.length == requestedHosts.length do throwError "unused functional host declaration"
    return (entries, hosted) : ExportM (List ClosedDeclaration × List HostedSignature)).run ⟨nominals,sourceTarget,borrowedText,vectorAppend,privateOptionalU32,privateVectorLength,privateEnumResult,privateEnumMatch,privateStrLiterals,privateOptionalRecord,privateOptionalU32Match,privateVectorIndex,privateNestedOptionalRecord,signedFields,liveIndex,liveUpdate,signedCasts,optionValues,signedStores,optionResults,resultInputs,textResults,realReads,removeName,scalarEnumMatch,moduleText.toName,inlineRecordCalls⟩ |>.run {}).toIO
      {fileName := "closed functional scalar export",fileMap := default} {env := env}
  let records := state.records
  let enums := state.enums
  if frontRemoval then
    unless entries.length == 1 && sourceTarget.isSome && hosted.isEmpty && enums.isEmpty &&
        entries.all (fun e => (frontRemovePushes records e).isSome) do
      throw (IO.userError "expected a checked vector front removal")
  if liveUpdate then
    unless sourceTarget.isSome && !privateProductResults && vectorAppend &&
        hosted.isEmpty && records.isEmpty && enums.isEmpty && entries.length == roots.length &&
        entries.all (fun entry => (liveUpdateCount entry).isSome) do
      throw (IO.userError "expected closed live vector transfers or push chains")
  if realReads then
    unless liveIndex && records.isEmpty && entries.all (fun f =>
        f.result == .f64 && f.loopInfo.isNone && match f.parameters, f.tree with
        | [.vector .f64], .vectorIndex .f64 (.param 0) (.cast .usize (.literal k)) =>
          k.val < 4294967295
        | [.vector .f64, .u32], .bind .usize (.ret (.cast .usize (.param 1)))
            (.vectorIndex .f64 (.param 0) (.local 0)) => true
        | _, _ => false) do
      throw (IO.userError "expected direct f64 vector reads")
  if liveIndex then
    unless sourceTarget.isSome && !privateProductResults && hosted.isEmpty &&
        enums.isEmpty && entries.length == roots.length &&
        (realReads || entries.all (liveIndexBody records)) do
      throw (IO.userError "expected a closed live vector read with a checked u32 selector")
  if stringChoices then
    -- The public projection copies immutable contents. Neither branch may
    -- compute a new slice, call a helper or escape an intermediate borrow.
    let refuse := IO.userError "expected a closed choice between borrowed text parameters"
    unless borrowedText && entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      let .branch (.atom (.param flag)) (.ret (.param yes)) (.ret (.param no)) := entry.tree
        | throw refuse
      let ps := entry.parameters
      unless entry.result == .str && entry.loopInfo.isNone && ps.length == 3 &&
          ps.count .str == 2 && ps[flag]? == some .bool &&
          ps[yes]? == some .str && ps[no]? == some .str do throw refuse
  if textResults then
    unless sourceTarget.isSome && borrowedText && entries.length == roots.length &&
        hosted.isEmpty && records.isEmpty && enums.isEmpty && entries.all textResultBody do
      throw (IO.userError "expected a conditional borrowed text Rust Result")
  if resultInputs then
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        records.all flatResultRecord && enums.isEmpty && entries.all (resultInputBody records) do
      throw (IO.userError "expected a direct scalar Rust Result match")
  if optionResults then
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty && entries.all optionResultBody do
      throw (IO.userError "expected a scalar Option match returning a Rust Result")
  let fieldOptions := optionValues && !records.isEmpty
  if fieldOptions then
    unless entries.length == roots.length && hosted.isEmpty && enums.isEmpty &&
        entries.all (optionFields records) do
      throw (IO.userError "expected a conditional flat record with scalar Option fields")
  else if optionValues then
    unless entries.length == roots.length && hosted.isEmpty &&
        enums.isEmpty && entries.all scalarOptionValue &&
        entries.all (fun entry => some entry.result == (entries.head?).map (·.result)) do
      throw (IO.userError "expected a direct or conditional scalar Option result")
  if signedCasts then
    let refuse := IO.userError "expected a direct signed i32 to u32 cast"
    unless entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      unless entry.parameters == [.i32] && entry.result == .u32 && entry.loopInfo.isNone do
        throw refuse
      let .ret (.cast .u32 (.param 0)) := entry.tree | throw refuse
  if livePair then
    unless sourceTarget.isSome && !privateProductResults && roots.length == 1 &&
        entries.length == 1 && hosted.isEmpty && enums.isEmpty && entries.all (pairUpdate records) do
      throw (IO.userError "expected one checked pair of updated record states or a word and updated state")
  if textStores then
    let refuse := IO.userError "expected a borrowed string copied into one owned field"
    unless sourceTarget.isSome && borrowedText && entries.length == roots.length &&
        hosted.isEmpty && enums.isEmpty && !privateProductResults do throw refuse
    for entry in entries do
      let [.record id, .str] := entry.parameters | throw refuse
      let some layout := records[id]? | throw refuse
      let [field] := layout.fields.toList | throw refuse
      let .bind .string (.text .toOwned (.param 1)) (.ret (.record parent [.local 0])) :=
        entry.tree | throw refuse
      unless entry.result == .record id && parent == id && field.ty == .string &&
          layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone do
        throw refuse
  if signedStores then
    -- A functional replacement checks the value only. A mutable caller
    -- must independently establish the original place and store schedule.
    let refuse := IO.userError "expected a direct replacement of one signed i32 field"
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        enums.isEmpty && !privateProductResults do throw refuse
    for entry in entries do
      let [.record id, .i32] := entry.parameters | throw refuse
      let some layout := records[id]? | throw refuse
      let [field] := layout.fields.toList | throw refuse
      let .ret (.record parent [.param 1]) := entry.tree | throw refuse
      unless entry.result == .record id && parent == id && field.ty == .i32 &&
          layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone do
        throw refuse
  if signedFields then
    let refuse := IO.userError "expected a direct signed field on a flat record"
    unless entries.length == roots.length && hosted.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      let [.record id] := entry.parameters | throw refuse
      let .ret (.field parent index (.param 0)) := entry.tree | throw refuse
      let some layout := records[id]? | throw refuse
      let some field := layout.fields[index]? | throw refuse
      unless parent == id && entry.result == .i32 && field.ty == .i32 &&
          layout.complete && !layout.erased && !layout.product &&
          layout.fields.all (fun f => [.i32, .u32, .bool].contains f.ty) do throw refuse
  let isOptionalRecord : Scalar → Bool
    | .optionalRecord _ => true
    | _ => false
  for entry in entries.take roots.length do
    if !privateProductResults && (isOptionalRecord entry.result || entry.parameters.any isOptionalRecord) then
      throw (IO.userError "public Aeneas optional records are outside current admission")
    if (!privateProductResults && !livePair && hasProduct records entry.result) ||
        entry.parameters.any (hasProduct records) then
      throw (IO.userError "public product signatures are outside current admission")
  for entry in entries.take roots.length do
    if entry.parameters.contains .usize || entry.result == .usize || entry.result == .bytes then
      throw (IO.userError "public Aeneas usize/slice results are outside current admission")
  for entry in entries.take roots.length do
    if !stringChoices && entry.result == .str then
      throw (IO.userError "public borrowed string results are outside current admission")
  for record in records do
    if record.fields.any (fun field => match field.ty with | .optionalRecord _ => true | _ => false) then
      throw (IO.userError "functional optional record fields require separate lowering")
    if record.fields.any (fun field => field.ty == .str) then
      throw (IO.userError "functional borrowed string fields are outside current admission")
    if record.fields.any (fun field => field.ty == .usize || field.ty == .bytes) then
      throw (IO.userError "pointer-aware Aeneas aggregate fields are outside current admission")
  -- Only the explicitly checked output constructors above can expose a
  -- scalar Option field. Both input modes check a single direct match.
  for entry in entries do
    if !(liveIndex || optionResults) && entry.parameters.any isOption then
      throw (IO.userError "Aeneas option parameters are outside current admission")
    if entry.loopInfo.isSome && (isOption entry.result || hasOptionMatch entry.tree ||
        ((encode entry.tree).splitOn "{\"option\":").length > 1) then
      throw (IO.userError "Aeneas options in loops are outside current admission")
  for record in records do
    if !fieldOptions && record.fields.any (fun field => isOption field.ty) then
      throw (IO.userError "Aeneas option record fields are outside current admission")
  -- Results likewise: results, constructors and matches in loop-free bodies.
  for entry in entries do
    if !resultInputs && entry.parameters.any isResult then
      throw (IO.userError "Aeneas result parameters are outside current admission")
    if entry.loopInfo.isSome && (isResult entry.result || hasResultMatch entry.tree ||
        ((encode entry.tree).splitOn "{\"result\":").length > 1) then
      throw (IO.userError "Aeneas results in loops are outside current admission")
  for record in records do
    if record.fields.any (fun field => isResult field.ty) then
      throw (IO.userError "Aeneas result record fields are outside current admission")
  for record in records do
    unless validName record.declName.toString do throw (IO.userError "unsupported functional record name")
    if record.product then continue
    let some owner := env.getModuleIdxFor? record.declName | throw (IO.userError "record has no source owner")
    unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
      throw (IO.userError "record is outside selected source module")
  -- Payload enums in loops would need their own decoder.
  let payloadIds := (List.range records.size).filter (fun id => !records[id]!.variants.isEmpty)
  let rec holdsPayload (fuel : Nat) (ty : Scalar) : Bool := match fuel, ty with
    | 0, _ => true
    | fuel+1, .record id => !records[id]!.variants.isEmpty || records[id]!.fields.any (fun f => holdsPayload fuel f.ty)
    | fuel+1, .vector element => match element with | .record id => holdsPayload fuel (.record id) | _ => false
    | fuel+1, .optionalRecord id => holdsPayload fuel (.record id)
    | fuel+1, .option payload => holdsPayload fuel payload
    | fuel+1, .result ok err => holdsPayload fuel ok || holdsPayload fuel err
    | _, _ => false
  unless payloadIds.isEmpty do
    -- A root may take or return a payload enum itself: the emitter shows it as
    -- the default emitter's `{ $tag, … }` object. Records holding one are not
    -- admitted at the boundary yet.
    let directPayload : Scalar → Bool
      | .record id => !records[id]!.variants.isEmpty
      | _ => false
    for entry in entries.take roots.length do
      if entry.parameters.any (fun ty => !directPayload ty && holdsPayload 257 ty) ||
          (!directPayload entry.result && holdsPayload 257 entry.result) then
        throw (IO.userError "payload enums at the export boundary are outside current admission")
    for entry in entries do
      if entry.loopInfo.isSome then
        throw (IO.userError "payload enums in loop units are outside current admission")
      for ty in entry.parameters do
        if holdsPayload 257 ty && !(ty matches .record _) then
          throw (IO.userError "payload enums inside vectors, options or results are outside current admission")
        if let .record id := ty then
          if records[id]!.variants.isEmpty && holdsPayload 257 ty then
            throw (IO.userError "records holding payload enums as parameters are outside current admission")
    for record in records do
      if record.fields.any (fun f => !(f.ty matches .record _) && holdsPayload 257 f.ty) then
        throw (IO.userError "payload enums inside vectors, options or results are outside current admission")
    unless state.optionalRecords.isEmpty do
      throw (IO.userError "payload enums with optional records are outside current admission")
  let payloadCases := (List.range records.size).filter (fun id => !records[id]!.product && holdsPayload 257 (.record id))
    |>.map (fun id => "_root_." ++ records[id]!.declName.toString)
  for info in enums do
    unless validName info.declName.toString && validName info.observer.toString &&
        info.constructors.all (fun row => validName row.1.toString) do
      throw (IO.userError "unsupported functional enum name")
    let observedNames := #[info.declName, info.observer] ++ info.constructors.map Prod.fst
    for observedName in observedNames do
      let some owner := env.getModuleIdxFor? observedName | throw (IO.userError "enum observation has no source owner")
      unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throw (IO.userError "enum observation is outside selected source module")
  let plans ← entries.mapM fun entry => entry.parameters.zipIdx |>.mapM fun (ty,index) =>
    parameterPlan records ty s!"p{index}" privateVectors privateEnums (optionalRecords := hostWireRecords)
      (liveIndex := liveIndex) (optionResults := optionResults) (resultInputs := resultInputs)
  let hostPlans ← hosted.mapM fun (_, _, parameters, _) =>
    parameters.zipIdx |>.mapM fun (ty, index) => parameterPlan records ty s!"h{index}" true false
  let loopPlans ← entries.mapM fun entry => entry.loopInfo.mapM fun info =>
    parameterPlan records info.result "result" privateVectors privateEnums (optionalRecords := hostWireRecords)
  let decoderPlans := plans.flatten ++ loopPlans.filterMap id
  let decodedVectors := ((decoderPlans ++ hostPlans.flatten).flatMap
    (fun plan => plan.vectorCodecs ++ plan.optionalVectors)).eraseDups
  let decodedEnums := (decoderPlans.flatMap (·.enumCodecs)).eraseDups
  let decodedOptions := (decoderPlans.flatMap (·.optionalRecordCodecs)).eraseDups
  let expandedVectorProofs := privateNestedOptionalRecord || (vectorAppend && (privateVectorLength || privateVectorIndex))
  let privateRoundtrip :=
    decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    decodedEnums.flatMap (fun id => (enumDecoderName id ++ "_roundtrip") ::
      (List.range enums[id]!.constructors.size).map (enumLiteralDecoderName id)) ++
    decodedOptions.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")
  let codecs := enumCodecDefinitions enums scalarEnumMatch ++
    (if privateEnumResult then enumResultCodecDefinitions enums else "") ++
    (if privateEnumMatch then enumMatchDefinitions enums else "") ++ (← codecDefinitions records) ++
    (← optionalRecordCodecDefinitions records state.optionalRecords privateNestedOptionalRecord) ++
    (← optionalRecordDecoderDefinitions records decodedOptions) ++
    (← if resultInputs then resultPayloadDecoders records else pure "") ++
    (← privateVectorDefinitions records decodedVectors expandedVectorProofs (!hosted.isEmpty)
      (decoderPlans.flatMap (·.optionalVectors))) ++ privateEnumDefinitions enums decodedEnums
  let mappedVectorRules := if expandedVectorProofs then
      "AeneasScalar.evalVectorLength_mapped" ::
        decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip_mapped")
    else []
  let codecNames := (List.range records.size).map (fun id => s!"encodeRecord{id}") ++ (enums.toList.zipIdx.flatMap (fun (info,id) => (List.range info.constructors.size).map (fun index => s!"enum_observe{id}_{index}")))
  let layouts := layoutTerms records
  let mut programs := ""
  let loops := entries.any (fun entry => hasLoop entry.tree)
  let callDefinition := if loops || !hosted.isEmpty then "noncomputable def" else "def"
  let callNames := hosted.map (fun (calleeName, _, _, _) => calleeName) ++ entries.map (·.callee)
  let mut decoders := ""
  let mut proofs := ""
  for (((calleeText, _, _, result), hostPlan), index) in (hosted.zip hostPlans).zipIdx do
    decoders := decoders ++ callDecoder callDefinition index calleeText hostPlan result
  let mut documents := []
  let mut byteProofs := ""
  let mut encodingState : EncodingState := {}
  let mut byteLemmas : List String := []
  for (((entry,parameters),loopPlan),i) in ((entries.zip plans).zip loopPlans).zipIdx do
    let program := s!"program{i}"
    programs := programs ++ s!"def {program} : Tree := {term entry.tree}\n"
    let names := entry.parameters.zipIdx |>.map (fun (_,j) => s!"p{j}")
    let binders := entry.parameters.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
    let values := entry.parameters.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
    let source := "_root_." ++ entry.callee ++ " " ++ String.intercalate " " names
    let index := hosted.length + i
    decoders := decoders ++ callDecoder callDefinition index entry.callee parameters entry.result
    let calleeFinish := if parameters.all (·.checks.isEmpty) then
        s!"exact (calls_lookup{index} _).trans (by rfl)\n"
      else
        "simp only [" ++ String.intercalate "," ([s!"calls_lookup{index}", s!"callDecoder{index}"] ++
          aggregateRoundtripRules parameters) ++ "]\n"
    let callRules ← (callees entry.tree).eraseDups.mapM fun calleeName => do
      let some index := callNames.findIdx? (· == calleeName)
        | throw (IO.userError "missing checked resolver declaration")
      pure [s!"calls_lookup{index}", s!"callDecoder{index}"]
    let observationRules := (List.range enums.size).flatMap (fun id =>
      [s!"enum_tag{id}"] ++ (if scalarEnumMatch then [s!"enum_tag_literal{id}"] else []) ++ [s!"readEnum{id}"])
    let textCalls := (entry.textCalls ++ (entry.loopInfo.map (·.textCalls)).getD []).eraseDups
    let ordered := textCalls.any ordNames.contains
    let textCalls := if textCalls.contains ``Aeneas.Std.core.cmp.impls.OrdU32.clamp
      then textCalls ++ [``Aeneas.Std.UScalar.clamp] else textCalls
    let textAliases := textCalls.filterMap fun aliasDecl =>
      if aliasDecl.getPrefix.toString == "AeneasBorrowedText" then none else some ("_root_." ++ aliasDecl.toString)
    let inlinedRules := state.inlined.map fun inlinedDecl => "_root_." ++ inlinedDecl.toString
    let simps := [program] ++ callRules.flatten ++ inlinedRules ++
      (if state.reassociated then ["Aeneas.Std.bind_assoc"] else []) ++
      (if state.substitutedOk then ["Aeneas.Std.bind_ok"] else []) ++ ["evalCalls","evalArguments","evalExpr","equalValues","evalCondition","castValue","AeneasScalar.WordOp.apply","AeneasScalar.WrapOp.apply","AeneasScalar.ShiftOp.apply","AeneasScalar.LongCmp.apply","AeneasScalar.LongOp.apply",
      "Aeneas.Std.lift","massert","bne","Bool.beq_eq_decide_eq","pure_tc_eq","bind_tc_eq","UScalar.eq_equiv_bv_eq","AeneasScalar.u32_cases","AeneasScalar.u8_cases","AeneasScalar.unit_eta"] ++
      codecNames ++ observationRules ++
      (if textCalls.isEmpty then [] else "evalText" :: textAliases) ++
      privateRoundtrip ++ mappedVectorRules ++
      (if hosted.isEmpty then [] else decodedVectors.map (fun element => vectorDecoderName element ++ "_empty")) ++
      (if state.usesWordArray then
        ["AeneasScalar.wordArrayGet_make", "evalArrayIndex", "List.map_cons", "List.map_nil",
         "Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok"] else []) ++
      (if liveIndex then ["AeneasPrivateDecoders.castLiteralIndex"] else []) ++
      (if privateVectorIndex then
        ["AeneasScalar.evalVectorIndex_encodeVector", "AeneasScalar.evalVectorIndex_mapped", "Aeneas.Std.bind_assoc"]
      else []) ++
      (if privateEnumResult then
        ["Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok", "AeneasScalar.bind_enumResult_cases"] ++
        (List.range enums.size).flatMap (fun id =>
          [s!"enum_result_match{id}", s!"encodeEnumOk{id}", s!"encodeEnumErr{id}"])
      else []) ++
      (if privateEnumMatch then
        ["evalEnumArmsCalls", "Aeneas.Std.bind_ok"] ++ (List.range enums.size).flatMap
          (fun id => [s!"enum_match{id}", s!"bind_enum_match{id}"])
      else []) ++
      (if privateOptionalU32Match || !state.optionalRecords.isEmpty then
        ["Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok", "AeneasScalar.bind_option_record_cases"]
      else []) ++
      (if privateOptionalU32Match then ["AeneasScalar.evalOptionalU32_encoded"] else []) ++
      (if state.optionalRecords.isEmpty then [] else
        optionalRecordSimp ++
          (if privateNestedOptionalRecord then nestedOptionalRecordSimp [] else []) ++
          state.optionalRecords.flatMap (fun id =>
          [s!"optional_record_none{id}", s!"optional_record_some{id}", s!"optional_record_match{id}"])) ++
      (match removeName with
       | some removeDecl => ["_root_." ++ removeDecl.toString]
       | none => []) ++
      (if vectorAppend then ["evalVectorAppend","encodeVector","AeneasVectorAppend.push_bounded",
        "Aeneas.Std.alloc.vec.Vec.from_val","List.map_append","List.map_cons","List.map_nil",
        "List.length_append","List.length_nil","List.length_cons","List.nil_append","U32.max_eq",
        "Nat.reduceLT","Nat.reduceAdd","Nat.zero_add","ne_self_iff_false","ite_false","ite_true"] else []) ++
      (if records.any (·.product) then ["Aeneas.Std.uncurry"] else []) ++ ["List.mapM", "List.mapM.loop"] ++
      (if fieldOptions || entries.any (fun e => isOption e.result || hasOptionMatch e.tree) then ["AeneasScalar.encodeOption"] else []) ++
      (if optionResults || resultInputs || textResults ||
          entries.any (fun e => isResult e.result || hasResultMatch e.tree) then
        ["AeneasScalar.encodeResult", "Aeneas.Std.core.result.Result.unwrap",
         "Aeneas.Std.core.result.Result.expect", "Aeneas.Std.core.result.Result.unwrap_or",
         "Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch",
         "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual",
         "Aeneas.Std.core.convert.FromSame", "Aeneas.Std.core.convert.FromSame.from"] else []) ++
      (if payloadIds.isEmpty then [] else
        ["AeneasScalar.u32_literal_bv_eq", "AeneasScalar.sameValue", "AeneasScalar.sameValues"] ++
          payloadIds.flatMap (fun id => [s!"decodePayload{id}", s!"decodePayloadLax{id}"]))
    proofs := proofs ++ "theorem callee_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " : calls " ++ reprStr entry.callee ++ " [" ++ String.intercalate "," values ++
      "] = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++ calleeProof records (entry.parameters.zip names) (finish := calleeFinish) ++
      "#print axioms callee_eq" ++ toString i ++ "\n"
    if let (some loopInfo, some plan) := (entry.loopInfo, loopPlan) then
      proofs := proofs ++ (← loopProofText records i entry.parameters program source entry.equation.toString loopInfo plan simps)
    else
      -- Use metadata-based delta expansion, avoiding unstable auxiliary names
      -- in generated simp syntax. Every resulting proof is kernel checked.
      let unfold := if entry.matchers.isEmpty then
          "  conv_rhs => rw [_root_." ++ entry.equation.toString ++ "]\n"
        else "  scalar_expand_matchers _root_." ++ entry.callee ++ "\n"
      let (domain, facts, room) ← if frontRemoval then do
          let some n := frontRemovePushes records entry | throw (IO.userError "missing front removal")
          pure (liveUpdateProof n)
        else if liveUpdate then do
          let some count := liveUpdateCount entry | throw (IO.userError "missing push schedule")
          pure (liveUpdateProof count)
        else pure ("","",[])
      proofs := proofs ++ "theorem source_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++ domain ++
        " :\n  evalCalls calls [" ++ String.intercalate "," values ++ "] [] " ++ program ++
        " = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++
        unfold ++ facts ++
        (if frontRemoval then
          -- The pure element and remainder theorem is independent of the live Rust ABI.
          let frontLaw := if room.isEmpty then "AeneasFrontRemoval.front (.record 0) 1 encodeRecord0 p0"
            else "AeneasFrontRemoval.pushFront p0 p1 0 (by simpa only [U32.max_eq] using room0)"
          "  simpa [" ++ String.intercalate "," (room ++ simps) ++ "] using " ++ frontLaw ++ "\n"
        else if resultInputs || ((liveIndex || optionResults) && entry.parameters.any isOption) then
          "  cases p0 <;> scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
        else sourceProofTactic entry.tree program (room ++ simps) payloadCases ordered) ++
        "#print axioms source_eq" ++ toString i ++ "\n"
      -- A callee that takes a payload or private fieldless enum decodes it
      -- exactly, so every argument list either fails or runs the program (the
      -- checker's FnsOk).
      let payloadParam := fun (plan : ParameterPlan) => plan.checks.any fun check =>
        check.decoder.startsWith "decodePayload" || (scalarEnumMatch && check.decoder.startsWith "decodePrivateEnum")
      if parameters.any payloadParam && parameters.all (fun plan => payloadParam plan || plan.checks.isEmpty) &&
          entry.parameters.all (fun ty => match ty with | .record id => !records[id]!.variants.isEmpty | _ => true) then
        let binderNames := parameters.zipIdx.map fun (plan, j) => if payloadParam plan then s!"p{j}raw" else s!"p{j}"
        let decodes := parameters.zipIdx.filterMap fun (plan, j) =>
          plan.checks.head?.map fun check =>
            s!"    cases h{j} : {check.decoder} p{j}raw with\n    | none => exact .inl (by simp_all)\n    | some p{j} =>\n" ++
            s!"    have e{j} := {check.decoder}_sound _ _ h{j}; subst e{j}\n"
        let hyps := parameters.zipIdx.filterMap fun (plan, j) => if payloadParam plan then some s!"h{j}" else none
        proofs := proofs ++ s!"theorem call_ok{index} (vs : List Value) :\n  calls {reprStr entry.callee} vs = .fail .undef ∨\n" ++
          s!"    calls {reprStr entry.callee} vs = evalCalls calls vs [] {program} := by\n" ++
          s!"  rw [calls_lookup{index}]; unfold callDecoder{index}; split\n  next _ _ " ++ String.intercalate " " binderNames ++ " _ =>\n" ++
          String.join decodes ++
          s!"    exact .inr (by simpa [" ++ String.intercalate ", " hyps ++ s!"] using (source_eq{i} " ++ String.intercalate " " names ++ ").symm)\n" ++
          "  next => exact .inl rfl\n" ++ s!"#print axioms call_ok{index}\n"
    -- Scalar closed units need the same compositional byte witnesses as records
    -- and loops: whole-document rfl repeatedly normalizes nested encoders.
    let lemmaName := s!"program_bytes{i}"
    let (bodyLemma, nextState) := (bytesTree entry.tree).run encodingState
    encodingState := nextState
    byteProofs := byteProofs ++ s!"theorem {lemmaName} : encode {program} = {stringTerm (encode entry.tree)} := by simpa only [{program}] using {bodyLemma}\n"
    byteLemmas := byteLemmas ++ [lemmaName]
    documents := documents ++ ["(" ++ reprStr entry.callee ++ ",[" ++ String.intercalate "," (entry.parameters.map typeTerm) ++
      "]," ++ typeTerm entry.result ++ "," ++ program ++ ")"]
  let resolver := decoders ++ callDispatch callDefinition callNames
  let documentCode := (if enums.isEmpty then (match sourceTarget with
    | none => "documentWithRecords " ++ layouts
    | some target => "documentWithSourceTarget " ++ AeneasSourceTarget.term target ++ " " ++ layouts) else
      "documentWithEnumLayouts " ++ (match sourceTarget with | none => "none" | some target => "(some " ++ AeneasSourceTarget.term target ++ ")") ++ " " ++ layouts ++ " " ++ enumLayoutTerms enums) ++
    " [" ++ String.intercalate "," documents ++ "]"
  let hostTerms := hosted.map fun (calleeText, externalName, argumentTypes, returnType) =>
    "(" ++ reprStr calleeText ++ "," ++ reprStr externalName ++ "," ++ "[" ++ String.intercalate "," (argumentTypes.map typeTerm) ++ "]" ++ "," ++ typeTerm returnType ++ ")"
  let documentCode := match sourceTarget with
    | some target => if hosted.isEmpty then documentCode else
      "documentWithHosts [" ++ String.intercalate "," hostTerms ++ "] " ++
        AeneasSourceTarget.term target ++ " " ++ layouts ++ " " ++ enumLayoutTerms enums ++
        " [" ++ String.intercalate "," documents ++ "]"
    | none => documentCode
  let encapsulated := privateProductResults || liveIndex || liveUpdate || livePair || optionResults || resultInputs || textResults
  let resultEnvelope := if frontRemoval then "{\"live_aeneas_remove_front\":"
    else if realReads then "{\"live_aeneas_f64_index\":"
    else if textResults then "{\"live_aeneas_text_result\":"
    else if resultInputs then "{\"live_aeneas_result_input\":"
    else if optionResults then "{\"live_aeneas_option_result\":"
    else if livePair then "{\"live_aeneas_pair\":"
    else if liveUpdate then "{\"live_aeneas_update\":"
    else if liveIndex then "{\"live_aeneas_index\":" else privateResultPrefix
  let documentCode := if encapsulated then
      "(" ++ reprStr resultEnvelope ++ " ++ (" ++ documentCode ++ ") ++ " ++ reprStr "}" ++ ")"
    else documentCode
  let targetProof := match sourceTarget with
    | none => ""
    | some target => "theorem source_target_bytes : AeneasSourceTarget.encode " ++ AeneasSourceTarget.term target ++
      " = " ++ stringTerm (AeneasSourceTarget.encode target) ++ " := by rfl\n"
  let documentRules :=
    (if !hosted.isEmpty then "documentWithHosts,hostedSignatureJSON,enumLayoutJSON,"
      else if !enums.isEmpty then "documentWithEnumLayouts,enumLayoutJSON," else "") ++
    (if sourceTarget.isSome then "documentWithSourceTarget,source_target_bytes," else "")
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasScalarMatcher\nimport AeneasCalls\nimport AeneasEncoding\n" ++ (if loops then "import AeneasFunctionalLoops\n" else "") ++
    (if frontRemoval then "import AeneasFrontRemoval\n" else "") ++
    (if vectorAppend then "import AeneasVectorAppend\n" else "") ++
    (if privateRoundtrip.isEmpty && !optionResults && !resultInputs then "" else "import AeneasPrivateDecoders\n") ++
    "set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n" ++
    "open Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasCallsArtifact\n" ++ codecs ++ programs ++ resolver ++ proofs ++ encodingState.code ++ byteProofs ++ targetProof ++
    "theorem json_matches : " ++ documentCode ++ " = include_str " ++ reprStr reference ++
    (" := by\n  byte_string_prepare\n  (conv_lhs => simp only [" ++ documentRules ++ "documentWithRecords, documentMany, declarationJSON, List.map, List.isEmpty, encodeScalar," ++ String.intercalate "," byteLemmas ++ "])\n  byte_string_finish\n") ++ "end AeneasCallsArtifact\n" ++ "#print axioms AeneasCallsArtifact.json_matches\n"
  let layoutValues := records.toList.map (fun r => (r.declName.toString,r.fields.toList.map (fun f => (f.label,f.ty))))
  let declarationValues := entries.map (fun e => (e.callee,e.parameters,e.result,e.tree))
  let enumValues := enums.toList.map (fun info => (info.declName.toString,info.constructors.toList.map Prod.snd))
  let documentBytes := if enums.isEmpty then match sourceTarget with
    | none => documentWithRecords layoutValues declarationValues
    | some target => documentWithSourceTarget target layoutValues declarationValues
    else documentWithEnumLayouts sourceTarget layoutValues enumValues declarationValues
  let documentBytes := match sourceTarget with
    | some target => if hosted.isEmpty then documentBytes else
      documentWithHosts hosted target layoutValues enumValues declarationValues
    | none => documentBytes
  IO.FS.writeFile output (if encapsulated then resultEnvelope ++ documentBytes ++ "}"
    else documentBytes)
  IO.FS.writeFile certificate cert
  return 0

private def exportOne (args : List String) (sourceEnv : Option Environment := none) : IO UInt32 := do
  -- Match the complete option list before consuming any private or hosted flags.
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--text-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (textResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--result-inputs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (resultInputs := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--option-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (optionResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-pair-updates"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (livePair := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--text-stores"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (textStores := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--signed-stores"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (signedStores := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-vector-updates"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (liveUpdate := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-front-removal"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (privateVectors := true) (privateProductResults := true) (frontRemoval := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-f64-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true) (realReads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-vector-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text", "--string-choices"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (borrowedText := true) (stringChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--option-values"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (optionValues := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-casts"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (signedCasts := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-fields"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (signedFields := true)
  let hostFile := match args.reverse with
    | file :: "--host-declarations" :: _ => some file
    | _ => none
  let requestedHosts ← match hostFile with
    | some file => loadHosts file
    | none => pure []
  let args := if hostFile.isSome then args.dropLast.dropLast else args
  let hostWireRecords := args.getLast? == some "--host-wire-records"
  let args := if hostWireRecords then args.dropLast else args
  if hostWireRecords && requestedHosts.isEmpty then
    throw (IO.userError "host wire record lowering requires authorized host declarations")
  let privateNestedOptionalRecord := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-nested-optional-record"
  let args := if privateNestedOptionalRecord then args.dropLast else args
  let privateVectorIndex := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-index"
  let args := if privateVectorIndex then args.dropLast else args
  let privateOptionalU32Match := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-u32-match"
  let args := if privateOptionalU32Match then args.dropLast else args
  let privateOptionalRecord := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-record"
  let args := if privateOptionalRecord then args.dropLast else args
  let privateStrLiterals := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-str-literals"
  let args := if privateStrLiterals then args.dropLast else args
  -- `--inline-record-calls` inlines source calls given record literals (the
  -- checker reads record results, not record parameters of helpers).
  let inlineRecordCalls := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--inline-record-calls"
  let args := if inlineRecordCalls then args.dropLast else args
  let scalarEnumMatch := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--scalar-enum-match"
  let args := if scalarEnumMatch then args.dropLast else args
  let privateEnumMatch := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-match"
  let args := if privateEnumMatch then args.dropLast else args
  let privateEnumResult := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-result"
  let args := if privateEnumResult then args.dropLast else args
  let privateVectorLength := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-length"
  let args := if privateVectorLength then args.dropLast else args
  let privateOptionalU32 := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-u32"
  let args := if privateOptionalU32 then args.dropLast else args
  let privateEnums := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-parameters"
  let args := if privateEnums then args.dropLast else args
  let privateVectors := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-parameters"
  let args := if privateVectors then args.dropLast else args
  let privateProductResults := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-product-results"
  let args := if privateProductResults then args.dropLast else args
  if privateVectors && !privateProductResults then
    throw (IO.userError "private vector parameters require --private-product-results")
  if privateEnums && !privateProductResults then
    throw (IO.userError "private enum parameters require --private-product-results")
  if privateNestedOptionalRecord && !(privateOptionalRecord && privateVectors && privateProductResults) then
    throw (IO.userError "private nested optional records require private optional records and vector parameters")
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--source-target64", header, source, leanModule] := args.take 10 then
    let targetModes := args.drop 10
    let combined := targetModes == ["--borrowed-text", "--vector-append"]
    let hostedText := !requestedHosts.isEmpty && targetModes == ["--borrowed-text"]
    if targetModes.isEmpty || combined || hostedText then
      if combined && !privateProductResults then
        throw (IO.userError "combined source target and borrowed text require --private-product-results")
      let target ← AeneasSourceTarget.load moduleText header source leanModule
      return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
        (borrowedText := combined || hostedText) (vectorAppend := combined)
        (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums)
        (privateOptionalU32 := privateOptionalU32) (privateVectorLength := privateVectorLength)
        (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch) (privateStrLiterals := privateStrLiterals)
        (privateOptionalRecord := privateOptionalRecord) (privateOptionalU32Match := privateOptionalU32Match)
        (privateVectorIndex := privateVectorIndex) (privateNestedOptionalRecord := privateNestedOptionalRecord)
        (requestedHosts := requestedHosts) (hostWireRecords := hostWireRecords)
  unless requestedHosts.isEmpty do
    throw (IO.userError "functional hosts require 64-bit source target provenance")
  if privateNestedOptionalRecord then
    throw (IO.userError "private nested optional records require 64-bit source target provenance")
  if privateVectorIndex then
    throw (IO.userError "private vector index requires 64-bit source target provenance")
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--nominal-types", translation, source] := args then
    return ← exportClosed moduleText roots output certificate reference (← AeneasNominal.load moduleText translation source) sourceEnv none (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--vector-append"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none false true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text", "--vector-append"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none true true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums || scalarEnumMatch) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult)
      (privateEnumMatch := privateEnumMatch || scalarEnumMatch) (scalarEnumMatch := scalarEnumMatch)
      (inlineRecordCalls := inlineRecordCalls)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration callee")
  -- Driver-only initialization: matcher metadata is read from the pinned Lean module.
  -- This IO action supplies no theorem or kernel axiom.
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let (((params,result,tree,matchers),state),_,_) ← ((do
    let info ← getConstInfo rootText.toName
    let some value := info.value? | throwError "expected definition"
    let (params,result,tree) ← declaration value info.type
    let mut matchers := []
    for declName in value.getUsedConstants do
      if (← getMatcherInfo? declName).isSome then matchers := matchers ++ [declName]
    return (params,result,tree,matchers) : ExportM (List Scalar × Scalar × Tree × List Name)).run {} |>.run {}).toIO
      {fileName := "functional scalar export",fileMap := default} {env := env}
  let records := state.records
  unless state.enums.isEmpty do throw (IO.userError "enum exports require --closed-calls whole-unit certificates")
  unless records.isEmpty do throw (IO.userError "record exports require --closed-calls whole-unit certificates")
  let names := params.zipIdx |>.map (fun (_,i) => s!"p{i}")
  let binders := params.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
  let values := params.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
  let source := "_root_." ++ rootText ++ " " ++ String.intercalate " " names
  let paramsTerm := "[" ++ String.intercalate "," (params.map typeTerm) ++ "]"
  let matcherCode := if matchers.isEmpty then "" else "scalar_expand_matchers _root_." ++ rootText ++ "\n  "
  let simpCode := matcherCode ++ "scalar_finish [program, eval, evalWith, evalExpr, AeneasScalar.WordOp.apply, AeneasScalar.WrapOp.apply, AeneasScalar.ShiftOp.apply, AeneasScalar.LongCmp.apply, AeneasScalar.LongOp.apply, equalValues, evalCondition, massert, bne, Bool.beq_eq_decide_eq, _root_." ++ rootText ++ ", pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq, AeneasScalar.u32_cases, AeneasScalar.u8_cases" ++ "]"
  -- Keep the source and exact include_str claims unchanged. Simplify the
  -- tree into string fragments before asking the kernel to compare bytes.
  -- Whole-document rfl duplicates the reduction of nested branch encoders.
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasEncoding\nimport AeneasScalarMatcher\nset_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasScalarArtifact\n" ++
    "def program : Tree := " ++ term tree ++ "\n" ++
    "theorem source_eq " ++ String.intercalate " " binders ++ " :\n  eval program [" ++ String.intercalate "," values ++ "] =\n" ++
    "    (do return " ++ valueCtor result ++ " (← " ++ source ++ ")) := by\n  " ++
    simpCode ++ "\n#print axioms source_eq\n" ++
    "theorem json_matches : document " ++ reprStr rootText ++ " " ++ paramsTerm ++ " " ++ typeTerm result ++
    " program = include_str " ++ reprStr reference ++ " := by\n" ++
    "  byte_string_prepare\n" ++
    "  (conv_lhs => simp only [document, program, List.map, encodeScalar, encode_branch_bytes,\n" ++
    "    encode_bind_bytes, encode_ret_bytes, encode_add_bytes, encode_sub_bytes, encode_div_bytes, encode_rem_bytes, encode_mul_bytes,\n" ++
    "    encodeCondition_atom_bytes, encodeCondition_less_bytes, encodeCondition_greater_bytes,\n" ++
    "    encodeExpr_equal_bytes, encodeExpr_different_bytes, encodeExpr_less_bytes,\n" ++
    "    encodeExpr_greater_bytes, encodeExpr_not_bytes])\n" ++
    "  byte_string_finish\n" ++
    "#print axioms json_matches\nend AeneasScalarArtifact\n"
  IO.FS.writeFile output (document rootText params result tree)
  IO.FS.writeFile certificate cert
  return 0

namespace AeneasExport

/-- Export one request using the enclosing Lean command's loaded environment.
The generated certificate still imports and proves against its named source module. -/
def fromEnvironment (env : Environment) (args : List String) : IO UInt32 :=
  exportOne args (some env)

end AeneasExport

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
