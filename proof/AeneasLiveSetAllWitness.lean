import AeneasCapturedIndex
import AeneasDrainLayout

set_option Aeneas.customDoElab false

namespace AeneasLiveSetAllWitness
open Lean Meta Aeneas.Std

private def requireOwner (owner declaration : Name) : MetaM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? declaration
    | throwError "Set All declaration has no imported source owner: {declaration}"
  unless env.header.moduleNames[index.toNat]? == some owner do
    throwError "Set All declaration has a different source owner: {declaration}"

private def definitionIn (owner declaration : Name) : MetaM Expr := do
  requireOwner owner declaration
  let .defnInfo info ← getConstInfo declaration
    | throwError "Set All requires a transparent source definition: {declaration}"
  pure info.value

private def checkedCall (expression : Expr) (arity : Nat) (reason : String) :
    MetaM (Name × Array Expr) := do
  let expression := expression.consumeMData
  let .const callee _ := expression.getAppFn | throwError reason
  let args := expression.getAppArgs
  unless args.size == arity do throwError reason
  pure (callee, args)

private def fieldIndex (nominal field : Name) : MetaM Nat := do
  let some info := getStructureInfo? (← getEnv) nominal
    | throwError "Set All requires a closed source record"
  let some field := info.fieldNames.findIdx? (· == field)
    | throwError "Set All projection is absent from the source record"
  pure field

private def tuple (model changed index : Expr) : MetaM Expr := do
  let rest ← mkAppM ``Prod.mk #[changed, index]
  mkAppM ``Prod.mk #[model, rest]

private def zero : U32 := 0#u32

/-- Read the Set All call chain in the linked extraction. The certificate
    additionally proves the complete entry equation against the first-order
    step. This check grants no authority to another loop or public root. -/
def check (owner root expectedLoop expectedBody model row : Name)
    (vectorField boolField : Name) : MetaM Json := do
  requireOwner owner model
  requireOwner owner row
  let rootValue ← definitionIn owner root
  let modelType := mkConst model
  let boolType := mkConst ``Bool
  let loopDecl ← lambdaTelescope rootValue fun params body => do
    let #[receiver, completed] := params | throwError "Set All root must take Model and Bool"
    unless (← inferType receiver) == modelType && (← inferType completed) == boolType &&
        body.isAppOfArity ``Aeneas.Std.bind 4 do
      throwError "Set All root must bind the loop on the original Model"
    let (callee, args) ← checkedCall body.getAppArgs[2]! 4 "Set All root must call its original loop"
    unless callee == expectedLoop && args[0]! == receiver && args[1]! == completed &&
        args[2]! == mkConst ``Bool.false && (← isDefEq args[3]! (mkConst ``zero)) do
      throwError "Set All loop callee, operands, or zero cursor differ"
    pure callee
  let loopValue ← definitionIn owner loopDecl
  let bodyDecl ← lambdaTelescope loopValue fun params expression => do
    let #[receiver, completed, changed, index] := params
      | throwError "Set All loop requires the original state and completion flag"
    unless expression.isAppOfArity ``loop 4 do
      throwError "Set All loop must use the original functional loop"
    let args := expression.getAppArgs
    unless (← isDefEq args[3]! (← tuple receiver changed index)) do
      throwError "Set All loop changes the incoming state"
    let receiverType ← inferType receiver
    let indexType ← inferType index
    unless receiverType == modelType && (← inferType completed) == boolType &&
        (← inferType changed) == boolType && indexType == mkConst ``U32 do
      throwError "Set All loop must preserve the original full-width U32 cursor"
    withLocalDeclD `model receiverType fun currentModel =>
      withLocalDeclD `changed boolType fun currentChanged =>
      withLocalDeclD `index indexType fun currentIndex => do
        let current ← tuple currentModel currentChanged currentIndex
        let step ← withTransparency .reducible <| whnf (mkApp args[2]! current)
        let (callee, operands) ← checkedCall step 4 "Set All loop must call one original body"
        unless callee == expectedBody && operands == #[completed, currentModel, currentChanged, currentIndex] do
          throwError "Set All loop body callee or captured operands differ"
        pure callee
  let _ ← definitionIn owner bodyDecl
  let field := model ++ vectorField
  let vector ← getConstInfo field
  let .forallE _ domain result _ := vector.type
    | throwError "Set All receiver must be an original vector projection"
  unless domain == modelType &&
      result.isAppOfArity ``alloc.vec.Vec 1 && result.getAppArgs == #[mkConst row] do
    throwError "Set All receiver must project the original vector and row types"
  let node ← getConstInfo (row ++ boolField)
  let .forallE _ domain result _ := node.type
    | throwError "Set All row update must be an original Bool projection"
  unless domain == mkConst row && result == boolType do
    throwError "Set All row update must use the original Bool field"
  let vectorIndex ← fieldIndex model vectorField
  let boolIndex ← fieldIndex row boolField
  let [modelCtor] := (← getConstInfoInduct model).ctors
    | throwError "Set All Model must have one constructor"
  AeneasCapturedIndex.requireSingleSite bodyDecl
    ⟨1, some field, 3, row, boolField,
      [(``Result.ok, 1), (``ControlFlow.cont, 2), (``Prod.mk, 2), (modelCtor, vectorIndex)]⟩ 2
  let layout ← AeneasDrainLayout.encodeRecord model
  pure <| Json.mkObj [
    ("format", toJson "aeneas-live-set-all-v1"),
    ("declaration", toJson root.toString),
    ("body", toJson bodyDecl.toString),
    ("vectorField", toJson vectorIndex), ("boolField", toJson boolIndex),
    ("layout", layout)]

end AeneasLiveSetAllWitness
