import Aeneas
import Lean

namespace AeneasVectorWriteback
open Lean Meta Aeneas.Std

/-- A scoped source check for a single Vec element writeback. The result path
    includes the enclosing success constructor and its destination fields.
    This check supplies no Core operation or public mutation semantics. -/
structure Shape where
  receiverParam : Nat
  receiverField : Option Name := none
  indexParam : Nat
  row : Name
  updatedField : Name
  resultPath : List (Name × Nat)

private def mentions (localTerm term : Expr) : Bool :=
  (term.find? (· == localTerm)).isSome

private def expect (condition : Bool) (reason : String) : MetaM Unit :=
  unless condition do throwError reason

private def checkResult (writeback : Expr) : Expr → List (Name × Nat) → MetaM Unit
  | result, [] =>
    expect (result.consumeMData == writeback) "result must contain the original writeback"
  | result, (ctor, field) :: path => do
    let result := result.consumeMData
    let args := result.getAppArgs
    expect (result.isAppOf ctor) "unexpected writeback result constructor"
    let some target := args[field]? | throwError "missing writeback result field"
    for i in [:args.size] do
      if i != field then
        expect (!mentions writeback args[i]!) "writeback result used more than once"
    checkResult writeback target path

-- Open the checked bind, or the exact Aeneas product destructor on its
-- success continuation. Its effect stays outside this traversal.
private def continuation (expr : Expr) : Expr :=
  let expr := expr.consumeMData
  if expr.isAppOfArity ``Aeneas.Std.uncurry 4 then expr.getAppArgs[3]! else expr

def checkReplacement (shape : Shape) (task replacement : Expr)
    (checkUpdatedValue : Expr → MetaM Unit) : MetaM Unit := do
  let env ← getEnv
  let some info := getStructureInfo? env shape.row | throwError "writeback row is not a structure"
  let .inductInfo row ← getConstInfo shape.row | throwError "writeback row is not inductive"
  let [ctor] := row.ctors | throwError "writeback row has multiple constructors"
  let replacement := replacement.consumeMData
  expect (row.numParams == 0 && replacement.isAppOfArity ctor info.fieldNames.size)
    "writeback must reconstruct the original row type"
  expect (info.fieldNames.contains shape.updatedField) "unknown writeback field"
  for i in [:info.fieldNames.size] do
    let field := info.fieldNames[i]!
    let projection := shape.row ++ field
    let value := replacement.getAppArgs[i]!.consumeMData
    if field == shape.updatedField then
      checkUpdatedValue value
    else
      expect (value == mkApp (mkConst projection) task)
        "writeback must preserve every other field of the indexed row"

/-- Consume the original closure once in the selected branch and require its
    result at the declared success path. The caller validates the row value. -/
def checkFinal (back body : Expr) (path : List (Name × Nat))
    (checkValue : Expr → MetaM Unit) : MetaM Unit := do
  let .letE binderName ty value result _ := body | throwError "expected a single final writeback let"
  expect (!mentions back ty && value.isApp && value.getAppFn == back &&
    value.getAppArgs.size == 1) "expected one unary call of the captured writeback closure"
  let replacement := value.getAppArgs[0]!
  expect (!mentions back replacement) "writeback closure escapes through replacement"
  checkValue replacement
  withLocalDeclD binderName ty fun updated => do
    let result := result.instantiate1 updated
    expect (!mentions back result) "writeback closure escapes or is used more than once"
    checkResult updated result path

private partial def checkBody (shape : Shape) (task back body : Expr) : MetaM Nat := do
  let body := body.consumeMData
  if body.isAppOfArity ``Aeneas.Std.bind 4 then
    let args := body.getAppArgs
    expect (!(args.extract 0 3).any (mentions back)) "writeback closure used before final update"
    let cont := args[3]!.consumeMData
    let arity := if cont.isAppOfArity ``Aeneas.Std.uncurry 4 then 2 else 1
    return ← lambdaTelescope (continuation cont) fun vars rest => do
      expect (vars.size == arity) "unexpected writeback continuation"
      return (← checkBody shape task back rest) + 1
  checkFinal back body shape.resultPath fun replacement =>
    checkReplacement shape task replacement fun value => do
      expect (value.isFVar && (← inferType value) == mkConst ``Bool)
        "writeback must use a previously evaluated Bool"
  return 0

private def isMutableIndex (term : Expr) : Bool :=
  term.isAppOfArity ``alloc.vec.Vec.index_mut 6

private def checkCall {α : Type} (shape : Shape) (receiver index call cont : Expr)
    (checkContinuation : Expr → Expr → Expr → MetaM α) : MetaM α := do
  let args := call.getAppArgs
  let taskType := mkConst shape.row
  let instanceArg := mkApp (mkConst ``core.slice.index.SliceIndexUsizeSlice [.zero]) taskType
  expect (args[0]! == taskType && args[1]! == mkConst ``Usize && args[2]! == taskType &&
    args[3]! == instanceArg) "writeback requires the exact usize SliceIndex instance"
  expect (args[4]! == receiver) "writeback receiver differs from the expected vector"
  expect (args[5]! == index) "writeback index differs from the expected index"
  expect (cont.isAppOfArity ``Aeneas.Std.uncurry 4) "writeback requires the original result pair"
  lambdaTelescope (continuation cont) fun vars body => do
    expect (vars.size == 2) "writeback requires a row and its closure"
    expect ((body.find? isMutableIndex).isNone) "additional mutable index inside writeback continuation"
    checkContinuation vars[0]! vars[1]! body

private def castIndex (index value : Expr) : Bool :=
  value.isAppOfArity ``Aeneas.Std.lift 2 &&
    value.getAppArgs[1]!.isAppOfArity ``UScalar.cast 3 &&
    value.getAppArgs[1]!.getAppArgs == #[mkConst ``UScalarTy.U32, mkConst ``UScalarTy.Usize, index]

private def rejectHiddenIndex (term : Expr) : MetaM Unit :=
  expect ((term.find? isMutableIndex).isNone) "registered mutable index appears outside the checked writeback"

-- Search the source continuation as written. Only the exact lift of a U32
-- index into Usize may change the syntactic index accepted at the call.
private partial def findSite {α : Type} (shape : Shape) (receiver original current body : Expr)
    (checkContinuation : Expr → Expr → Expr → MetaM α) : MetaM (List α) := do
  let body := body.consumeMData
  if let .letE _ _ value result _ := body then
    rejectHiddenIndex value
    return ← findSite shape receiver original current (result.instantiate1 value) checkContinuation
  if body.isAppOfArity ``ite 5 then
    let args := body.getAppArgs
    for argument in args.extract 0 3 do rejectHiddenIndex argument
    let left ← findSite shape receiver original current args[3]! checkContinuation
    let right ← findSite shape receiver original current args[4]! checkContinuation
    return left ++ right
  if body.isAppOfArity ``Aeneas.Std.bind 4 then
    let args := body.getAppArgs
    let call := args[2]!.consumeMData
    let cont := args[3]!.consumeMData
    if isMutableIndex call then
      return [← checkCall shape receiver current call cont checkContinuation]
    if castIndex original call then
      return ← lambdaTelescope cont fun vars rest => do
        expect (vars.size == 1) "unexpected usize cast continuation"
        findSite shape receiver original vars[0]! rest checkContinuation
  rejectHiddenIndex body
  return []

/-- Find one original typed index site and inspect its still-scoped row
    and writeback continuation. The caller supplies its precise use rule. -/
def withSingleSite {α : Type} (source : Name) (shape : Shape)
    (checkContinuation : Array Expr → Expr → Expr → Expr → MetaM α) : MetaM α := do
  let .defnInfo sourceDef ← getConstInfo source | throwError "expected a checked source definition"
  lambdaTelescope sourceDef.value fun vars body => do
    let some receiver := vars[shape.receiverParam]? | throwError "missing vector receiver parameter"
    let some index := vars[shape.indexParam]? | throwError "missing index parameter"
    let receiver := (shape.receiverField.map fun field => mkApp (mkConst field) receiver).getD receiver
    let [checked] ← findSite shape receiver index index body (checkContinuation vars)
      | throwError "expected one registered Vec::index_mut writeback"
    return checked

/-- Check an actual Boolean writeback and report the number of intervening binds. -/
def check (source : Name) (shape : Shape) : MetaM Nat :=
  withSingleSite source shape fun _ => checkBody shape

end AeneasVectorWriteback
