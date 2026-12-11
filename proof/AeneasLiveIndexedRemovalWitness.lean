import AeneasDrainLayout

set_option Aeneas.customDoElab false

namespace AeneasLiveIndexedRemovalWitness
open Lean Meta Aeneas.Std

structure Role where
  declarationName : Name
  loopName : Name
  bodyName : Name

private def sourceOwner (owner declaration : Name) : MetaM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? declaration
    | throwError "indexed removal declaration has no imported source owner: {declaration}"
  unless env.header.moduleNames[index.toNat]? == some owner do
    throwError "indexed removal declaration has a different source owner: {declaration}"

private def original (owner declaration : Name) : MetaM Expr := do
  sourceOwner owner declaration
  let .defnInfo info ← getConstInfo declaration
    | throwError "indexed removal requires a transparent source definition: {declaration}"
  pure info.value

private def direct (expression : Expr) (callee : Name) (arity : Nat) : MetaM (Array Expr) := do
  let expression := expression.consumeMData
  unless expression.isAppOfArity callee arity do
    throwError "indexed removal requires the exact call to {callee}"
  pure expression.getAppArgs

private def field (record suffix : Name) (codomain : Expr) : MetaM Nat := do
  let some layout := getStructureInfo? (← getEnv) record
    | throwError "indexed removal needs a closed source record"
  let projection := record ++ suffix
  let some index := layout.fieldNames.findIdx? (· == suffix)
    | throwError "indexed removal role is absent from its source record"
  let .forallE _ domain result _ := (← getConstInfo projection).type
    | throwError "indexed removal requires a source projection"
  unless domain == mkConst record && result == codomain do
    throwError "indexed removal field type differs from the original source role"
  pure index

private def sourceCursor (cursor : U32) : Result Usize := lift (UScalar.cast .Usize cursor)
private def zero : U32 := 0#u32

private structure Site where
  foreign : Name
  row : Name
  receiver : Expr
  cursor : Expr

-- Only an index binder produced by the direct widening of the current source
-- cursor can be used by the admitted opaque call. A cast from another cursor,
-- an arbitrary Usize, and an aliased/partial call do not admit the site.
private partial def countSites (site : Site) (index : Option Expr) (expression : Expr) : MetaM Nat := do
  let expression := expression.consumeMData
  if expression.getAppFn.isConstOf site.foreign then
    let some widened := index | throwError "Vec::remove has no current full-width cursor binder"
    let args ← direct expression site.foreign 4
    unless ← isDefEq args[2]! site.receiver do
      throwError "Vec::remove receiver differs from the checked Model vector field"
    let _ ← AeneasVectorRemoveBinding.checkCall site.foreign ⟨mkConst site.row, args[2]!, widened⟩ expression
    return 1
  if expression.isAppOfArity ``Aeneas.Std.bind 4 then
    let args := expression.getAppArgs
    let left ← countSites site index args[2]!
    let isWidening ← if ← isDefEq args[0]! (mkConst ``Usize) then
      isDefEq args[2]! (mkApp (mkConst ``sourceCursor) site.cursor)
      else pure false
    let right ← if isWidening then
      lambdaTelescope args[3]! fun params body => do
        let #[bound] := params | throwError "Vec::remove requires one widened cursor binder"
        countSites site (some bound) body
      else countSites site index args[3]!
    return left + right
  match expression with
  | .app f a => return (← countSites site index f) + (← countSites site index a)
  | .lam binder domain body info =>
    withLocalDecl binder info domain fun value => countSites site index (body.instantiate1 value)
  | .letE binder domain value body _ => do
    let left ← countSites site index value
    let right ← withLetDecl binder domain value fun binding => countSites site index (body.instantiate1 binding)
    return left + right
  | .proj _ _ inner => countSites site index inner
  | _ => pure 0

private def stateTuple (model changed cursor : Expr) : MetaM Expr := do
  mkAppM ``Prod.mk #[model, ← mkAppM ``Prod.mk #[changed, cursor]]

private def exactLoopEntry (owner entry : Name) (role : Role) (isClear : Bool) : MetaM Unit := do
  lambdaTelescope (← original owner entry) fun params body => do
    let call ← direct body ``Aeneas.Std.bind 4
    let args ← direct call[2]! role.loopName (if isClear then 3 else 4)
    let want ← if isClear then
      let #[model] := params | throwError "clear must take the original Model"
      pure #[model, mkConst ``Bool.false]
    else
      let #[model, id, flag] := params | throwError "remove requires the original change function"
      pure #[model, id, flag]
    unless args.pop == want && (← isDefEq args.back! (mkConst ``zero)) do
      throwError "indexed removal root changes its initial cursor or captured operands"

private def exactLoop (owner : Name) (role : Role) (isClear : Bool) : MetaM Unit := do
  lambdaTelescope (← original owner role.loopName) fun params body => do
    let args ← direct body ``loop 4
    if isClear then
      let #[model, changed, cursor] := params | throwError "clear loop requires three state operands"
      let initial ← stateTuple model changed cursor
      unless ← isDefEq args[3]! initial do throwError "clear loop changes its incoming state"
      withLocalDeclD `model (← inferType model) fun current =>
        withLocalDeclD `changed (mkConst ``Bool) fun dirty =>
          withLocalDeclD `cursor (mkConst ``U32) fun currentCursor => do
            let step ← withTransparency .reducible <| whnf (mkApp args[2]! (← stateTuple current dirty currentCursor))
            let operands ← direct step role.bodyName 3
            unless operands == #[current, dirty, currentCursor] do
              throwError "clear loop changes the current state passed to its body"
    else
      let #[model, id, flag, cursor] := params | throwError "remove loop requires four operands"
      unless args[3]! == cursor do throwError "remove loop changes its incoming cursor"
      withLocalDeclD `cursor (mkConst ``U32) fun currentCursor => do
        let step ← withTransparency .reducible <| whnf (mkApp args[2]! currentCursor)
        let operands ← direct step role.bodyName 4
        unless operands == #[model, id, flag, currentCursor] do
          throwError "remove loop changes its captured operands"

/-- Admit a single exact opaque call in an already opened source body. -/
def requireSingleSite (foreign row : Name) (receiver cursor body : Expr) : MetaM Unit := do
  let site := ⟨foreign, row, receiver, cursor⟩
  unless (← countSites site none body) == 1 do
    throwError "indexed removal body requires exactly one original Vec::remove call"

private def bodySite (owner model row projection foreign : Name) (role : Role) (arity : Nat) : MetaM Unit := do
  lambdaTelescope (← original owner role.bodyName) fun params body => do
    unless params.size == arity &&
        (← inferType params[0]!) == mkConst model && (← inferType params.back!) == mkConst ``U32 do
      throwError "indexed removal body requires the original Model and U32 cursor"
    requireSingleSite foreign row (mkApp (mkConst projection) params[0]!) params.back! body

private def encode (role : Role) : Json :=
  Json.mkObj [("declaration", toJson role.declarationName.toString),
    ("loop", toJson role.loopName.toString), ("body", toJson role.bodyName.toString)]

/-- Check the source identities and operand binders. The calling fixture also
    proves full entry and step equations. The LLBC side must separately check
    the live capture, observations, allocation-only drop, and unwind. -/
def check (owner model row vectorName idName doneName foreign change : Name)
    (remove clear : Role) : MetaM Json := do
  sourceOwner owner model
  sourceOwner owner row
  sourceOwner owner foreign
  AeneasVectorRemoveBinding.checkDeclaration foreign
  let vector ← field model vectorName (mkApp (mkConst ``alloc.vec.Vec [Level.zero]) (mkConst row))
  let id ← field row idName (mkConst ``U32)
  let done ← field row doneName (mkConst ``Bool)
  lambdaTelescope (← original owner remove.declarationName) fun params body => do
    let #[receiver, wanted] := params | throwError "remove must take Model and ID"
    let args ← direct body change 3
    unless args == #[receiver, wanted, mkConst ``Bool.true] do
      throwError "remove must select the exact true specialization of change"
  exactLoopEntry owner change remove false
  exactLoopEntry owner clear.declarationName clear true
  exactLoop owner remove false
  exactLoop owner clear true
  bodySite owner model row (model ++ vectorName) foreign remove 4
  bodySite owner model row (model ++ vectorName) foreign clear 3
  let layout ← AeneasDrainLayout.encodeRecord model
  pure <| Json.mkObj [
    ("format", toJson "aeneas-live-indexed-removal-v1"), ("layout", layout),
    ("vectorField", toJson vector), ("idField", toJson id), ("doneField", toJson done),
    ("remove", encode remove), ("clear", encode clear), ("vecRemove", toJson foreign.toString),
    ("cursorBits", toJson (32 : Nat)), ("indexBits", toJson (64 : Nat))]

end AeneasLiveIndexedRemovalWitness
