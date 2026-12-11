import TodoDomLinked
import AeneasDrainLayout
import AeneasScalarTactics
import CoreDispatchPrefix

set_option Aeneas.customDoElab false

namespace AeneasTodoEventPrefix
open Aeneas.Std TodoMvcModel

def select (code : U32) : Option Action :=
  match code with
  | 0#uscalar => some .Submit
  | 1#uscalar => some .Change
  | 2#uscalar => some .Click
  | 3#uscalar => some .DoubleClick
  | 4#uscalar => some .FocusOut
  | 5#uscalar => some .KeyDown
  | 6#uscalar => some .HashChange
  | _ => none

theorem from_host_is_pure (handle : U32) : js_dom.Event.from_host handle = .ok { raw := handle } := by
  rw [js_dom.Event.from_host.eq_def]

theorem exact_conversion (code : U32) : Action.Insts.CoreConvertTryFromU32Tuple.try_from code =
    .ok (match select code with | none => .Err () | some action => .Ok action) := by
  scalar_expand_matchers Action.Insts.CoreConvertTryFromU32Tuple.try_from
  scalar_expand_matchers select
  cases code
  dsimp
  split_ifs <;> (try subst_vars) <;> rfl

theorem original_discriminants (action : Action) :
    select (Discriminant.read_discriminant action : U32) = some action := by
  cases action <;> rfl

private def inlineRoute (app : App) (selectModel : todo.Model → Result todo.Model)
    (updateView : App → Bool → Result Unit) : Result App := do
  let model ← selectModel app.model
  updateView { app with model, editing := none } false
  .ok { app with model, editing := none }

noncomputable def branch (app : App) (event : js_dom.Event) : Action → Result App
  | .Submit => add app event
  | .Change => change app event
  | .Click => click app event
  | .DoubleClick => begin_edit app event
  | .FocusOut => finish_edit app event true
  | .KeyDown => keyboard app event
  | .HashChange => inlineRoute app route apply

theorem source_dispatch (app : App) (code handle : U32) :
    on_event app code handle =
      (match select code with | none => .ok app | some action => branch app { raw := handle } action) := by
  rw [on_event.eq_def, from_host_is_pure]
  simp only [bind_ok, exact_conversion]
  cases h : select code with
  | none => rfl
  | some action => cases action <;> rfl

theorem unknown_keeps_app (app : App) (code handle : U32) (unknown : select code = none) :
    on_event app code handle = .ok app := by rw [source_dispatch, unknown]

theorem known_keeps_exact_event_handle (app : App) (action : Action) (handle : U32) :
    on_event app (Discriminant.read_discriminant action : U32) handle =
      branch app { raw := handle } action := by rw [source_dispatch, original_discriminants]

open Lean Meta in
private def checkDirect (action callee : Name) (literal : Option Bool := none) : MetaM Json :=
  withLocalDeclD `app (mkConst ``App) fun app =>
    withLocalDeclD `event (mkConst ``js_dom.Event) fun event => do
      let args := #[app, event] ++ (literal.map toExpr).toArray
      let original := mkApp3 (mkConst ``branch) app event (mkConst action)
      unless ← isDefEq original (mkAppN (mkConst callee) args) do
        throwError "the attested direct handler differs from the proved dispatch branch"
      pure <| Json.mkObj [("kind", toJson "direct"), ("callee", toJson callee.toString),
        ("literal", toJson literal)]

open Lean Meta in
private def checkInline (action first second : Name) : MetaM Json :=
  withLocalDeclD `app (mkConst ``App) fun app =>
    withLocalDeclD `event (mkConst ``js_dom.Event) fun event => do
      let original := mkApp3 (mkConst ``branch) app event (mkConst action)
      let callee := mkApp3 (mkConst ``inlineRoute) app (mkConst first) (mkConst second)
      unless ← isDefEq original callee do
        throwError "the attested inline calls differ from the proved dispatch branch"
      pure <| Json.mkObj [("kind", toJson "inline"), ("calls", toJson [first.toString, second.toString])]

open Lean Elab Command in
run_cmd do
  let data ← liftTermElabM do
    let .inductInfo action ← getConstInfo ``Action | throwError "missing original Action declaration"
    let actionLayout ← AeneasDrainLayout.encodeRecord ``Action
    let .ok discriminants := (actionLayout.getObjVal? "discriminants").bind (fromJson? (α := Array Nat))
      | throwError "missing checked U32 action tags"
    let specs := [
      (``Action.Submit, ← checkDirect ``Action.Submit ``add),
      (``Action.Change, ← checkDirect ``Action.Change ``change),
      (``Action.Click, ← checkDirect ``Action.Click ``click),
      (``Action.DoubleClick, ← checkDirect ``Action.DoubleClick ``begin_edit),
      (``Action.FocusOut, ← checkDirect ``Action.FocusOut ``finish_edit (some true)),
      (``Action.KeyDown, ← checkDirect ``Action.KeyDown ``keyboard),
      (``Action.HashChange, ← checkInline ``Action.HashChange ``route ``apply)]
    unless action.ctors == specs.map Prod.fst && discriminants.size == specs.length do
      throwError "the checked dispatch must cover every original Action constructor once"
    let arms := specs.zipIdx |>.map fun ((ctor, role), ordinal) => Json.mkObj
      [("tag", toJson discriminants[ordinal]!), ("constructor", toJson ctor.toString), ("role", role)]
    let app ← AeneasDrainLayout.encodeRecord ``App
    let event ← AeneasDrainLayout.encodeRecord ``js_dom.Event
    pure <| Json.mkObj [("format", toJson "aeneas-live-dispatch-v1"),
      ("root", toJson (``on_event).toString), ("app", app), ("event", event),
      ("enum", actionLayout), ("arms", toJson arms)]
  liftIO <| IO.FS.writeFile "dispatch-roles.json" (data.compress ++ "\n")
  logInfo "Checked the original Aeneas event conversion, dispatch, and nominal roles"

#print axioms from_host_is_pure
#print axioms exact_conversion
#print axioms original_discriminants
#print axioms source_dispatch
#print axioms unknown_keeps_app
#print axioms known_keeps_exact_event_handle

end AeneasTodoEventPrefix
