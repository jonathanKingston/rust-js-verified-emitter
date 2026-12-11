import Aeneas
import Lean

/- Checked Aeneas mount tail. The upstream restore/route/render proof supplies
   the original Model and queried Element; this file never lowers that prefix. -/
namespace AeneasMountListeners
open Lean Meta Aeneas.Std

structure Authorities where
  apply : Name
  required : Name
  focus : Name
  actionCode : Name
  listenElement : Name
  listenWindow : Name
  host : Name

structure Registration where
  event : String
  action : Nat
  window : Bool
  deriving Repr, ToJson

structure Tail where
  root : Name
  app : Name
  model : Name
  element : Name
  listener : Name
  host : Name
  initialField : Nat
  modelField : Nat
  editingField : Nat
  rawElementField : Nat
  focusSelector : String
  rootSelector : String
  steps : Array Registration
  deriving Repr

def Tail.encode (tail : Tail) (artifacts : Json) : String :=
  (Json.mkObj [
    ("format", toJson "aeneas-mount-listener-tail-v1"), ("artifacts", artifacts),
    ("root", toJson tail.root.toString), ("app", toJson tail.app.toString),
    ("model", toJson tail.model.toString), ("element", toJson tail.element.toString),
    ("listener", toJson tail.listener.toString), ("host", toJson tail.host.toString),
    ("listenersField", toJson tail.initialField), ("modelField", toJson tail.modelField),
    ("editingField", toJson tail.editingField), ("rawElementField", toJson tail.rawElementField),
    ("focusSelector", toJson tail.focusSelector), ("rootSelector", toJson tail.rootSelector),
    ("steps", toJson tail.steps)
  ]).compress ++ "\n"

private def expect (ok : Bool) (reason : String) : MetaM Unit :=
  unless ok do throwError reason

private def args (expression : Expr) (head : Name) (count : Nat) (reason : String) :
    MetaM (Array Expr) := do
  let expression := expression.consumeMData
  expect (expression.isAppOfArity head count) reason
  pure expression.getAppArgs

private def definition (declName : Name) : MetaM Expr := do
  let .defnInfo info ← getConstInfo declName
    | throwError "mount listener witness requires a transparent source declaration"
  pure info.value

private def bound (expression : Expr) (reason : String) : MetaM (Expr × Expr) := do
  let terms ← args expression ``Aeneas.Std.bind 4 reason
  pure (terms[2]!, terms[3]!)

private def withValue {α} (continuation : Expr) (next : Expr → Expr → MetaM α) :
    MetaM α :=
  lambdaTelescope continuation fun values body => do
    let #[value] := values | throwError "mount requires the original unary continuation"
    next value body

private def success (expression : Expr) : MetaM Expr := do
  let expression := expression.consumeMData
  unless expression.isAppOfArity ``Result.ok 2 do
    throwError "mount expected a source success, found {← ppExpr expression}"
  pure expression.getAppArgs[1]!

private structure Record where
  nominal : Name
  ctor : Name
  fields : Array Name

private def record (type : Expr) : MetaM Record := do
  let .const nominal [] := type.consumeMData | throwError "mount requires a closed record"
  let some schema := getStructureInfo? (← getEnv) nominal | throwError "mount requires a record"
  let .inductInfo info ← getConstInfo nominal | throwError "mount requires a record inductive"
  let [ctor] := info.ctors | throwError "mount requires one record constructor"
  expect (info.numParams == 0 && info.numIndices == 0 && schema.parentInfo.isEmpty)
    "mount requires a closed record"
  pure ⟨nominal,ctor,schema.fieldNames⟩

private def projection (schema : Record) (receiver value : Expr) : MetaM Nat := do
  let some field := schema.fields.findIdx? (fun field =>
      value == mkApp (mkConst (schema.nominal ++ field)) receiver)
    | throwError "listener host must receive the original record's raw field"
  expect (← isDefEq (← inferType value) (mkConst ``U32)) "listener handle must be U32"
  pure field

private def literal (expression : Expr) : MetaM String := do
  let terms ← args expression ``toStr 2 "mount requires the original borrowed string literal"
  let .lit (.strVal contents) := terms[0]! | throwError "mount requires a closed string literal"
  let .forallE _ _ (.forallE _ boundType _ _) _ := (← getConstInfo ``toStr).type
    | throwError "unexpected Str literal declaration"
  let proof := terms[1]!
  expect (!proof.hasLooseBVars && !proof.hasFVar &&
    (← isDefEq (← inferType proof) (boundType.instantiate1 terms[0]!)))
    "mount requires the original closed UTF-8 literal bound"
  expect (contents.toByteArray.size ≤ U32.max) "mount literal exceeds its source bound"
  pure contents

private def zeroHandle : U32 := 0#u32

private def checkWrapper (wrapper host : Name) (element listener : Record) (window : Bool) :
    MetaM (Option Nat) := do
  lambdaTelescope (← definition wrapper) fun formals body => do
    expect (formals.size == if window then 2 else 3) "listener wrapper argument count differs"
    let (call, cont) ← bound body "listener wrapper must call its original host first"
    let forwarded ← args call host 3 "listener wrapper must call the authorized registration host"
    let field ← if window then
      do
        expect (← isDefEq forwarded[0]! (mkConst ``zeroHandle))
          "window listener requires the original literal zero target"
        pure none
      else
        do pure (some (← projection element formals[0]! forwarded[0]!))
    let start := if window then 0 else 1
    expect (forwarded[1]! == formals[start]! && forwarded[2]! == formals[start+1]!)
      "listener wrapper reordered kind or action"
    withValue cont fun returned rest => do
      let wrapped ← args (← success rest) listener.ctor 1 "listener wrapper must construct the original raw-only listener"
      expect (wrapped == #[returned]) "listener wrapper replaced the returned host handle"
      pure field

private def checkHost (host : Name) : MetaM Unit := do
  let .axiomInfo info ← getConstInfo host
    | throwError "listener host must be the original opaque registration declaration"
  let returned ← mkAppM ``Result #[mkConst ``U32]
  let action ← mkArrow (mkConst ``U32) returned
  let text ← mkArrow (mkConst ``Str) action
  let signature ← mkArrow (mkConst ``U32) text
  expect (← isDefEq info.type signature) "listener host has the wrong checked ABI"

private def actionTag (invocation : Expr) (code : Name) : MetaM Nat := do
  let candidates ← args invocation code 1 "mount must compute an original action before registration"
  let .const constructor [] := candidates[0]!.consumeMData
    | throwError "mount listener action must be a closed enum constructor"
  let ctor ← getConstInfoCtor constructor
  expect (ctor.numFields == 0 && ctor.numParams == 0) "mount listener action must be fieldless"
  -- Exact reduction of the retained Action.code declaration. This is
  -- specific to the selected constant applications, not enum reification.
  let some expanded ← unfoldDefinition? invocation (ignoreTransparency := true)
    | throwError "mount action code must be an original transparent definition"
  let mut reduced := expanded.consumeMData.headBeta
  while let .letE _ _ value body _ := reduced do
    reduced := (body.instantiate1 value).consumeMData
  let word ← success reduced
  let value ← mkAppM ``UScalar.val #[word]
  let some tag ← getNatValue? (← withTransparency .all (whnf value))
    | throwError "mount action code did not reduce to a U32"
  expect (tag < 4294967296) "mount action code is out of range"
  pure tag

private structure Scope where
  authority : Authorities
  app : Record
  listener : Record
  initial : Array Expr
  field : Nat
  target : Expr

private partial def registrations (scope : Scope) (vector expression : Expr)
    (seen : Array Registration) : MetaM (Array Registration) := do
  if expression.consumeMData.isAppOfArity ``Result.ok 2 then
    let fields ← args (← success expression) scope.app.ctor scope.initial.size
      "mount must return the original App layout"
    expect (fields == scope.initial.set! scope.field vector && !seen.isEmpty)
      "mount App return changes a field or discards the listener vector"
    return seen
  expect (seen.size < 256) "mount listener capacity requires a finite bounded sequence"
  let (compute, afterCode) ← bound expression "mount missing listener action computation"
  let tag ← actionTag compute scope.authority.actionCode
  withValue afterCode fun code rest => do
    let (call, afterListen) ← bound rest "mount must register before appending"
    let window := call.consumeMData.isAppOfArity scope.authority.listenWindow 2
    let eventArgs ← if window then
      args call scope.authority.listenWindow 2 "mount requires the original window listener"
    else
      args call scope.authority.listenElement 3 "mount requires the original element listener"
    let kind := if window then 0 else 1
    expect ((window || eventArgs[0]! == scope.target) && eventArgs[kind+1]! == code)
      "mount listener target or action changed"
    let event ← literal eventArgs[kind]!
    withValue afterListen fun listener rest => do
      let (push, afterPush) ← bound rest "mount must append the returned listener before another registration"
      let append ← args push ``alloc.vec.Vec.push 3 "mount requires the canonical Vec::push"
      expect (append == #[mkConst scope.listener.nominal, vector, listener])
        "mount append must retain previous listeners and append the returned handle"
      withValue afterPush fun next other =>
        registrations scope next other (seen.push ⟨event,tag,window⟩)

-- Find the original render/apply window in the functional root's bind chain.
-- Earlier helper bodies are intentionally left to the restore/route/install
-- checks. No values from their untrusted outputs enter the listener recipe.
private partial def afterRender {α} (applyDecl : Name) (expression : Expr) (fuel : Nat)
    (read : Expr → Expr → MetaM α) : MetaM α := do
  if fuel == 0 then throwError "mount render prefix depth exceeded"
  let (effect, continuation) ← bound expression "mount requires the original model/render prefix"
  if effect.consumeMData.isAppOfArity applyDecl 2 then
    let call := effect.getAppArgs
    expect (call[1]! == mkConst ``Bool.false) "mount render must keep its original no-save flag"
    withValue continuation fun _ rest => read call[0]! rest
  else
    withValue continuation fun _ rest => afterRender applyDecl rest (fuel-1) read

def check (root : Name) (authority : Authorities) : MetaM Tail := do
  checkHost authority.host
  let source ← definition root
  let _ ← args (← inferType source) ``Result 1 "mount source must be a closed App computation"
  afterRender authority.apply source 32 fun start prelude => do
    let app ← record (← inferType start)
    let initial ← args start app.ctor 3 "mount must render the original three-field App"
    let some vectorField := initial.findIdx? (·.isAppOfArity ``alloc.vec.Vec.new 1)
      | throwError "mount must begin with a fresh standard Vec"
    let some editingField := initial.findIdx? (·.isAppOfArity ``Option.none 1)
      | throwError "mount must initialize the original absent editing field"
    expect (← isDefEq initial[editingField]!.getAppArgs[0]! (mkConst ``U32))
      "mount editing field must be Option<u32>"
    let [modelField] := [0,1,2].filter (fun field => field != vectorField && field != editingField)
      | throwError "mount could not identify its original Model field"
    let model ← record (← inferType initial[modelField]!)
    let listener ← record initial[vectorField]!.getAppArgs[0]!
    let (focusQuery, focusNext) ← bound prelude "mount must query focus after initial render"
    let input ← args focusQuery authority.required 1 "mount must use the original required helper"
    let focusSelector ← literal input[0]!
    withValue focusNext fun focusElement afterQuery => do
      let (focus, rootNext) ← bound afterQuery "mount must finish focus before querying the listener root"
      let focusArgs ← args focus authority.focus 1 "mount must use the original focus helper"
      expect (focusArgs == #[focusElement]) "mount focus targets the wrong element"
      withValue rootNext fun _ rest => do
        let (rootQuery, ready) ← bound rest "mount must obtain the listener root"
        let inputs ← args rootQuery authority.required 1 "mount listener root must use the original required helper"
        let rootSelector ← literal inputs[0]!
        withValue ready fun target steps => do
          let element ← record (← inferType target)
          let some raw ← checkWrapper authority.listenElement authority.host element listener false
            | throwError "mount missing the element listener handle projection"
          let _ ← checkWrapper authority.listenWindow authority.host element listener true
          let plan ← registrations ⟨authority,app,listener,initial,vectorField,target⟩ initial[vectorField]! steps #[]
          pure ⟨root,app.nominal,model.nominal,element.nominal,listener.nominal,authority.host,
            vectorField,modelField,editingField,raw,focusSelector,rootSelector,plan⟩

end AeneasMountListeners
