import AeneasVectorWriteback
import AeneasDrainLayout

set_option Aeneas.customDoElab false

namespace AeneasLiveTitleEditWitness
open Lean Meta Aeneas.Std

private def sourceOwner (owner declaration : Name) : MetaM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? declaration
    | throwError "title edit requires an imported source declaration"
  unless env.header.moduleNames[index.toNat]? == some owner do
    throwError "title edit declaration has a different source owner: {declaration}"

private def valueIn (owner declaration : Name) : MetaM Expr := do
  sourceOwner owner declaration
  let .defnInfo info ← getConstInfo declaration
    | throwError "title edit requires a transparent source definition"
  pure info.value

private def direct (expression : Expr) (callee : Name) (arity : Nat) : MetaM (Array Expr) := do
  let expression := expression.consumeMData
  unless expression.isAppOfArity callee arity do
    throwError "title edit requires the exact call to {callee}"
  pure expression.getAppArgs

private def field (record suffix : Name) (codomain : Expr) : MetaM Nat := do
  let some layout := getStructureInfo? (← getEnv) record
    | throwError "title edit requires a closed source record"
  let some index := layout.fieldNames.findIdx? (· == suffix)
    | throwError "title edit role is absent from the source record"
  let .forallE _ domain result _ := (← getConstInfo (record ++ suffix)).type
    | throwError "title edit requires a source projection"
  unless domain == mkConst record && result == codomain do
    throwError "title edit role has the wrong field type"
  pure index

private def advance (cursor : U32) : Result U32 := cursor + 1#u32
private def zero : U32 := 0#u32

/-- The exact index site is shared with the old Boolean checker. Here every
    reachable branch consumes the same binder once: one converted-title
    replacement or an identity writeback after the checked increment. -/
def checkSite (site model row vectorName idName titleName fromView : Name) : MetaM Unit := do
  let shape : AeneasVectorWriteback.Shape :=
    ⟨2, some (model ++ vectorName), 3, row, titleName, []⟩
  let modelFields ← getConstInfoInduct model
  let [modelCtor] := modelFields.ctors | throwError "title edit requires one Model constructor"
  let vectorField ← field model vectorName (mkApp (mkConst ``alloc.vec.Vec [.zero]) (mkConst row))
  AeneasVectorWriteback.withSingleSite site shape fun vars task back body => do
    let #[wanted, title, _, cursor] := vars | throwError "title edit body requires the four original operands"
    let branches ← direct body ``ite 5
    let comparison ← direct branches[1]! ``Eq 3
    let taskId := mkApp (mkConst (row ++ idName)) task
    unless comparison == #[mkConst ``U32, taskId, wanted] do
      throwError "title edit must compare selected row ID with the original requested ID"
    let matched ← direct branches[3]! ``Aeneas.Std.bind 4
    let convert ← direct matched[2]! fromView 1
    unless convert == #[title] do
      throwError "title edit converter must use the original selected text"
    lambdaTelescope matched[3]! fun values tail => do
      let #[owned] := values | throwError "title edit must bind one owned String"
      unless (← inferType owned) == mkConst ``String do throwError "title edit replacement must be owned text"
      AeneasVectorWriteback.checkFinal back tail
        [(``Result.ok, 1), (``ControlFlow.done, 2), (``Prod.mk, 3), (``Prod.mk, 2)] fun replacement =>
          AeneasVectorWriteback.checkReplacement shape task replacement fun updated =>
            unless updated == owned do throwError "title edit replacement must use the bound converted title"
    let missed ← direct branches[4]! ``Aeneas.Std.bind 4
    unless ← isDefEq missed[2]! (mkApp (mkConst ``advance) cursor) do
      throwError "title edit mismatch must check the original cursor increment before the identity writeback"
    lambdaTelescope missed[3]! fun values tail => do
      let #[_] := values | throwError "title edit mismatch increment must bind one cursor"
      AeneasVectorWriteback.checkFinal back tail
        [(``Result.ok, 1), (``ControlFlow.cont, 2), (``Prod.mk, 2), (modelCtor, vectorField)] fun replacement =>
          unless replacement == task do throwError "title edit mismatch must consume the writeback with its original row"

private def checkEntry (owner entry loopName remove trim isEmpty : Name) : MetaM Unit := do
  lambdaTelescope (← valueIn owner entry) fun vars body => do
    let #[model, wanted, input] := vars | throwError "title edit requires the original three inputs"
    let root ← direct body ``Aeneas.Std.bind 4
    let args ← direct root[2]! trim 1
    unless args == #[input] do throwError "title edit must trim the original input"
    lambdaTelescope root[3]! fun vars inner => do
      let #[title] := vars | throwError "title edit must bind its trimmed view"
      let test ← direct inner ``Aeneas.Std.bind 4
      let testArgs ← direct test[2]! isEmpty 1
      unless testArgs == #[title] do throwError "title edit must test the trimmed view for emptiness"
      lambdaTelescope test[3]! fun vars selected => do
        let #[empty] := vars | throwError "title edit requires the checked empty test"
        let arms ← direct selected ``ite 5
        let condition ← direct arms[1]! ``Eq 3
        unless condition == #[mkConst ``Bool, empty, mkConst ``Bool.true] do
          throwError "title edit branch must use the original emptiness result"
        let removed ← direct arms[3]! remove 2
        unless removed == #[model, wanted] do throwError "empty title must call remove on the original receiver and ID"
        let nonempty ← direct arms[4]! ``Aeneas.Std.bind 4
        let loopArgs ← direct nonempty[2]! loopName 4
        unless loopArgs.pop == #[model, wanted, title] && (← isDefEq loopArgs.back! (mkConst ``zero)) do
          throwError "title edit loop must start on the original operands at cursor zero"

private def checkLoop (owner loopName bodyName : Name) : MetaM Unit := do
  lambdaTelescope (← valueIn owner loopName) fun vars body => do
    let #[model, wanted, title, cursor] := vars | throwError "title edit loop requires four operands"
    let args ← direct body ``loop 4
    unless ← isDefEq args[3]! (← mkAppM ``Prod.mk #[model, cursor]) do
      throwError "title edit loop must use the original Model and cursor as state"
    withLocalDeclD `model (← inferType model) fun current =>
      withLocalDeclD `cursor (mkConst ``U32) fun index => do
        let pair ← mkAppM ``Prod.mk #[current, index]
        let step ← withTransparency .reducible <| whnf (mkApp args[2]! pair)
        let stepArgs ← direct step bodyName 4
        unless stepArgs == #[wanted, title, current, index] do
          throwError "title edit loop changes the captured inputs or current iteration state"

def check (owner entry loopName body remove model row vectorName idName titleName trim isEmpty fromView : Name) :
    MetaM Json := do
  for declaration in [model, row, body, remove, trim, isEmpty, fromView] do sourceOwner owner declaration
  let vector ← field model vectorName (mkApp (mkConst ``alloc.vec.Vec [.zero]) (mkConst row))
  let id ← field row idName (mkConst ``U32)
  let title ← field row titleName (mkConst ``String)
  checkEntry owner entry loopName remove trim isEmpty
  checkLoop owner loopName body
  checkSite body model row vectorName idName titleName fromView
  let layout ← AeneasDrainLayout.encodeRecord model
  pure <| Json.mkObj [
    ("format", toJson "aeneas-live-title-edit-v1"), ("layout", layout),
    ("declaration", toJson entry.toString), ("loop", toJson loopName.toString), ("body", toJson body.toString),
    ("vectorField", toJson vector), ("idField", toJson id), ("titleField", toJson title),
    ("trim", toJson trim.toString), ("isEmpty", toJson isEmpty.toString), ("fromView", toJson fromView.toString),
    ("emptyRemove", toJson remove.toString), ("cursorBits", toJson (32 : Nat)), ("indexBits", toJson (64 : Nat))]

end AeneasLiveTitleEditWitness
