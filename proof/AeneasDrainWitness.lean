import AeneasVectorRemoveBinding
import Lean

/- The imported functional source determines all record and projection roles.
   The live caller's observation/failure schedule needs a separate provenance
   check. Successful pure record reconstruction grants no target copyback. -/
namespace AeneasDrainWitness
open Lean Meta Aeneas.Std

structure Plan where
  root : Name
  loop : Name
  body : Name
  record : Name
  fields : Array Name
  vectorField : Nat
  element : Name
  elementFields : Array Name
  rawField : Nat
  remove : Name
  consume : Name
  host : Name
  deriving Repr

private def names (values : Array Name) : Json :=
  .arr (values.map (fun entry => .str entry.toString))

def Plan.encode (plan : Plan) (artifacts : Json) : String :=
  (Json.mkObj [
    ("format", toJson "aeneas-external-drain-v1"), ("artifacts", artifacts),
    ("root", toJson plan.root.toString), ("loop", toJson plan.loop.toString),
    ("body", toJson plan.body.toString), ("record", toJson plan.record.toString),
    ("fields", names plan.fields), ("vectorField", toJson plan.vectorField),
    ("element", toJson plan.element.toString), ("elementFields", names plan.elementFields),
    ("rawField", toJson plan.rawField), ("remove", toJson plan.remove.toString),
    ("consume", toJson plan.consume.toString), ("host", toJson plan.host.toString),
    ("index", toJson (0 : Nat)), ("target", toJson "live-drain-unit")
  ]).compress ++ "\n"

private def expect (condition : Bool) (reason : String) : MetaM Unit :=
  unless condition do throwError reason

private def appArgs (expression : Expr) (head : Name) (arity : Nat) (reason : String) :
    MetaM (Array Expr) := do
  let expression := expression.consumeMData
  expect (expression.isAppOfArity head arity) reason
  pure expression.getAppArgs

private def unaryCallee (expression value : Expr) (reason : String) : MetaM Name := do
  let expression := expression.consumeMData
  let .const declaration _ := expression.getAppFn | throwError reason
  expect (expression.getAppArgs == #[value]) reason
  pure declaration

private def definition (declaration : Name) : MetaM Expr := do
  let .defnInfo info ← getConstInfo declaration
    | throwError "drain source requires a transparent definition: {declaration}"
  pure info.value

private structure Record where
  nominal : Name
  ctor : Name
  fields : Array Name

private def record (ty : Expr) : MetaM Record := do
  let .const nominal _ := ty.consumeMData | throwError "drain expects a closed nominal record"
  let some info := getStructureInfo? (← getEnv) nominal
    | throwError "drain expects the source record structure"
  let .inductInfo source ← getConstInfo nominal
    | throwError "drain expects a closed record layout"
  let [ctor] := source.ctors | throwError "drain expects one record constructor"
  expect (source.numParams == 0 && !info.fieldNames.isEmpty) "drain requires a closed record"
  pure ⟨nominal, ctor, info.fieldNames⟩

private def Record.projections (schema : Record) (receiver : Expr) : Array Expr :=
  schema.fields.map fun field => mkApp (mkConst (schema.nominal ++ field)) receiver

private def projection (schema : Record) (receiver projected : Expr) (reason : String) : MetaM Nat :=
  match (schema.projections receiver).findIdx? (· == projected.consumeMData) with
  | some index => pure index
  | none => throwError reason

private def constructed (schema : Record) (expression : Expr) (expected : Array Expr) :
    MetaM Unit := do
  let actual ← appArgs expression schema.ctor schema.fields.size
    "drain must reconstruct the original record"
  expect (actual == expected) "drain record reconstruction changes another field or discards the remainder"

private def success (expression : Expr) : MetaM Expr := do
  let values ← appArgs expression ``Result.ok 2 "drain expected the original success continuation"
  pure values[1]!

private partial def withTupleFields {α} (count : Nat) (expression : Expr)
    (read : Array Expr → Expr → MetaM α) : MetaM α := do
  if count == 1 then
    return ← lambdaTelescope expression fun terms body => do
      expect (terms.size == 1) "drain result continuation has the wrong arity"
      read terms body
  let args ← appArgs expression ``uncurry 4 "drain requires the original product continuation"
  lambdaTelescope args[3]! fun terms body => do
    if count == 2 then
      expect (terms.size == 2) "drain result must bind both product fields"
      read terms body
    else
      expect (terms.size == 1) "drain result must bind the original product fields in order"
      withTupleFields (count - 1) body fun rest output => read (terms ++ rest) output

private partial def tupleFields (count : Nat) (expression : Expr) : MetaM (Array Expr) := do
  if count == 1 then
    pure #[expression]
  else
    let pair ← appArgs expression ``Prod.mk 4 "drain termination must return the original field tuple"
    pure (#[pair[2]!] ++ (← tupleFields (count - 1) pair[3]!))

private def zeroIndex : Usize := 0#usize

private def checkedGuard (guard decideGuard length : Expr) : MetaM Expr := do
  let args ← appArgs guard ``LT.lt 4 "drain guard must compare zero and the observed length"
  expect (args[3]! == length && (← isDefEq args[2]! (mkConst ``zeroIndex)))
    "drain guard must compare the original full-width length with zero"
  let canonical ← mkAppM ``LT.lt #[args[2]!, length]
  expect (← isDefEq guard canonical) "drain guard uses a different ordering instance"
  let decision ← appArgs decideGuard ``UScalar.decLt 3 "drain guard requires the original Usize decider"
  expect (decision == #[mkConst ``UScalarTy.Usize, args[2]!, length])
    "drain decider observes a different index or length"
  pure args[2]!

private def checkConsumer (consume authorized : Name) (row : Record) : MetaM Nat := do
  let value ← definition consume
  lambdaTelescope value fun terms body => do
    let #[receiver] := terms | throwError "drain requires a unary removed-row consumer"
    let actual ← appArgs body authorized 1 "drain consumer must call the original authorized host"
    let rawField ← projection row receiver actual[0]! "drain host must read the original removed-row field"
    expect (← isDefEq (← inferType actual[0]!) (mkConst ``U32)) "drain host field must be U32"
    let .axiomInfo info ← getConstInfo authorized
      | throwError "drain authorized host must remain the original opaque declaration"
    expect (← isDefEq info.type (← mkArrow (mkConst ``U32) (← mkAppM ``Result #[mkConst ``Unit])))
      "drain authorized host must be U32 to Result Unit"
    pure rawField

private def checkBody (root loopDecl bodyDecl remove authorized : Name) (schema : Record) :
    MetaM Plan := do
  let value ← definition bodyDecl
  lambdaTelescope value fun terms body => do
    let #[receiver] := terms | throwError "drain loop body requires one record"
    let .letE _ _ length selected _ := body.consumeMData
      | throwError "drain body must first observe the current vector length"
    let observed ← appArgs length ``alloc.vec.Vec.len 2 "drain body must use the canonical Vec length"
    let field ← projection schema receiver observed[1]! "drain length must project the same record's vector"
    let row ← record observed[0]!
    let scope := selected.instantiate1 length
    let dispatch ← appArgs scope ``ite 5 "drain body requires the original length branch"
    let zero ← checkedGuard dispatch[1]! dispatch[2]! length
    let done ← appArgs (← success dispatch[4]!) ``ControlFlow.done 3 "drain empty edge must terminate"
    let fields ← tupleFields schema.fields.size done[2]!
    let projections := schema.projections receiver
    expect (fields == projections) "drain empty edge changes a caller field"
    let bind ← appArgs dispatch[3]! ``Aeneas.Std.bind 4 "drain nonempty edge must begin with checked remove"
    let _ ← AeneasVectorRemoveBinding.checkCall remove ⟨observed[0]!, observed[1]!, zero⟩ bind[2]!
    withTupleFields 2 bind[3]! fun results rest => do
      let #[removed, remaining] := results | throwError "drain remove must return a row and remainder"
      let invoke ← appArgs rest ``Aeneas.Std.bind 4 "drain must consume the removed row before continuing"
      let consume ← unaryCallee invoke[2]! removed "drain consumer must receive the removed row once"
      let raw ← checkConsumer consume authorized row
      lambdaTelescope invoke[3]! fun unit continuation => do
        expect (unit.size == 1) "drain expected a unary host success continuation"
        let cont ← appArgs (← success continuation) ``ControlFlow.cont 3 "drain success must continue"
        constructed schema cont[2]! (projections.set! field remaining)
        pure ⟨root, loopDecl, bodyDecl, schema.nominal, schema.fields, field,
          row.nominal, row.fields, raw, remove, consume, authorized⟩

/-- Authorize the particular source equation shape. Standard-library identity
    and host authorization come from the caller's checked source provenance. -/
def check (root remove authorized : Name) : MetaM Plan := do
  let value ← definition root
  lambdaTelescope value fun terms body => do
    let #[receiver] := terms | throwError "drain root requires one record"
    let schema ← record (← inferType receiver)
    let invocation ← appArgs body ``Aeneas.Std.bind 4 "drain root must invoke one loop and return its fields"
    let loopDecl ← unaryCallee invocation[2]! receiver "drain root must pass the original record to its loop"
    withTupleFields schema.fields.size invocation[3]! fun fields result =>
      do constructed schema (← success result) fields
    let loopValue ← definition loopDecl
    lambdaTelescope loopValue fun terms calls => do
      let #[app] := terms | throwError "drain loop requires one record"
      let loopArgs ← appArgs calls ``loop 4 "drain loop must use the original functional loop"
      expect (loopArgs[3]! == app) "drain loop must begin with the original record"
      let bodyDecl ← lambdaTelescope loopArgs[2]! fun terms step => do
        let #[state] := terms | throwError "drain loop requires one body"
        unaryCallee step state "drain loop must call its original body with the current state"
      checkBody root loopDecl bodyDecl remove authorized schema

end AeneasDrainWitness
