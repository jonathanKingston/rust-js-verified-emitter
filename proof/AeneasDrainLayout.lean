import AeneasDrainWitness

/- Public layout facts read from the checked functional declaration. This
   exporter admits only the field shapes required by a live drain guard. -/
namespace AeneasDrainLayout
open Lean Meta Aeneas.Std

private def object (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", .str kind) :: fields)

private def fieldless (ty : Expr) (declName : Name) : MetaM Json := do
  let .inductInfo info ← getConstInfo declName | throwError "drain requires a closed fieldless enum"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      !info.ctors.isEmpty && info.ctors.length ≤ 256 do
    throwError "drain requires a closed fieldless enum"
  let word := mkConst ``U32
  let readerType := mkApp2 (mkConst ``Discriminant [.zero,.zero]) ty word
  let reader ← synthInstance? readerType
  let some (.const observer []) := reader.map Expr.consumeMData
    | throwError "drain enum requires the original closed U32 discriminant observer"
  let mut tags : Array Nat := #[]
  for constructor in info.ctors do
    let ctor ← getConstInfoCtor constructor
    unless ctor.numParams == 0 && ctor.numFields == 0 && ctor.induct == declName do
      throwError "drain fieldless enum constructor has payload"
    let observed := mkAppN (mkConst ``Discriminant.read_discriminant [.zero,.zero])
      #[ty, word, mkConst observer, mkConst constructor]
    let value ← mkAppM ``UScalar.val #[observed]
    let reduced ← withTransparency .all (whnf value)
    let some tag ← getNatValue? reduced | throwError "drain enum tag does not reduce to a numeral"
    unless tag < 4294967296 && !tags.contains tag do throwError "invalid drain enum tag"
    tags := tags.push tag
  pure (object "enum" [("nominal", toJson declName.toString), ("discriminants", toJson tags)])

private partial def shape (ty : Expr) (seen : List Name) (fuel : Nat) : MetaM Json := do
  if fuel == 0 then throwError "drain guard layout depth exceeded"
  let ty := ty.consumeMData
  if ty == mkConst ``Bool then return object "bool"
  if ← isDefEq ty (mkConst ``U32) then return object "u32"
  if ← isDefEq ty (mkConst ``String) then return object "string"
  if ty.isAppOfArity ``Option 1 then
    unless ← isDefEq ty.getAppArgs[0]! (mkConst ``U32) do
      throwError "drain guard admits only Option<u32>"
    return object "optional_u32"
  if ty.isAppOfArity ``alloc.vec.Vec 1 then
    let item ← shape ty.getAppArgs[0]! seen (fuel-1)
    unless (item.getObjVal? "kind").toOption == some (.str "record") do
      throwError "drain guard vector requires a nominal record element"
    return object "vector" [("element",item)]
  let .const nominal [] := ty | throwError "unsupported drain guard field type"
  let some structureInfo := getStructureInfo? (← getEnv) nominal
    | return ← fieldless ty nominal
  let .inductInfo info ← getConstInfo nominal | throwError "expected drain guard record"
  unless !seen.contains nominal && info.numParams == 0 && info.numIndices == 0 &&
      info.levelParams.isEmpty && structureInfo.parentInfo.isEmpty do
    throwError "drain guard requires closed nonrecursive records"
  let mut fields := #[]
  for index in [:structureInfo.fieldNames.size] do
    let label := structureInfo.fieldNames[index]!
    let some projection := structureInfo.getProjFn? index
      | throwError "missing drain guard field projection"
    let .forallE _ domain fieldType .default := (← getConstInfo projection).type
      | throwError "unexpected dependent drain guard field"
    unless domain == ty && !fieldType.hasLooseBVars do
      throwError "unexpected dependent drain guard field"
    let field ← shape fieldType (nominal :: seen) (fuel-1)
    fields := fields.push (Json.mkObj [("name",toJson label.toString),("type",field)])
  pure (object "record" [("nominal", toJson nominal.toString), ("fields", .arr fields)])

/-- Serialize a closed nominal declaration using the shared live guard schema. -/
def encodeRecord (nominal : Name) : MetaM Json := shape (mkConst nominal) [] 64

/-- The layout is derived from the same exact checked source as the drain plan.
    No supplemental LLBC layout or Rust record names are read here. -/
def encode (plan : AeneasDrainWitness.Plan) : MetaM String := do
  let guard ← encodeRecord plan.record
  let result := Json.mkObj [
    ("format", toJson "aeneas-live-drain-layout-v1"),
    ("root", toJson plan.root.toString),
    ("record", guard)
  ]
  pure (result.compress ++ "\n")

end AeneasDrainLayout
