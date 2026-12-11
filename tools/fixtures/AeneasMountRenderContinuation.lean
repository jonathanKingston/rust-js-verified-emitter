import AeneasTodoOwnedCopyEntrypoints
import AeneasMountOwnedComposition

set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace AeneasMountRenderContinuation
open Aeneas.Std TodoMvcModel AeneasScalar AeneasCallsArtifact

/-- The unchanged source schedule after computing the page. -/
noncomputable def afterView (page : todo.View) (editing : Option U32) : Result Unit := do
  let main ← view.required (toStr "#main")
  js_dom.Element.set_hidden main (page.total = 0#u32)
  let footer ← view.required (toStr "#footer")
  js_dom.Element.set_hidden footer (page.total = 0#u32)
  let clear ← view.required (toStr ".clear-completed")
  js_dom.Element.set_hidden clear (page.active = page.total)
  let toggle ← view.required (toStr ".toggle-all")
  let checked ← (if page.total = 0#u32 then .ok false else .ok (decide (page.active = 0#u32)) : Result Bool)
  js_dom.Element.set_checked toggle checked
  let count ← view.required (toStr ".todo-count strong")
  js_dom.Element.set_number_text count page.active
  let suffix ← (if page.active = 1#u32 then .ok (toStr " item left") else .ok (toStr " items left") : Result Str)
  let text ← view.required (toStr ".todo-count span")
  js_dom.Element.set_text text suffix
  view.select_filters page.filter
  let list ← view.required (toStr ".todo-list")
  let head ← js_dom.Element.first_element_child list
  let remaining ← view.render_loop editing page.rows list head 0#u32
  view.remove_remaining remaining

theorem source_render_split (model : todo.Model) (editing : Option U32) :
    view.render model editing = Aeneas.Std.bind (todo.view model) (fun page => afterView page editing) := by
  rw [view.render.eq_def]
  rfl

/-- The same checked renderer supplies these effects. Each premise binds the
    full original argument list and the effectful source result. -/
structure Callees (resolve : CallResolver) : Prop where
  required : ∀ selector, resolve "TodoMvcModel.view.required" [Value.str selector] =
    (do return encodeRecord6 (← view.required selector))
  hidden : ∀ node (flag : Bool), resolve "TodoMvcModel.js_dom.Element.set_hidden"
    [encodeRecord6 node, Value.boolean flag] =
    (do return Value.unit (← js_dom.Element.set_hidden node flag))
  checked : ∀ node (flag : Bool), resolve "TodoMvcModel.js_dom.Element.set_checked"
    [encodeRecord6 node, Value.boolean flag] =
    (do return Value.unit (← js_dom.Element.set_checked node flag))
  numberText : ∀ node value, resolve "TodoMvcModel.js_dom.Element.set_number_text"
    [encodeRecord6 node, Value.uint value] =
    (do return Value.unit (← js_dom.Element.set_number_text node value))
  text : ∀ node value, resolve "TodoMvcModel.js_dom.Element.set_text"
    [encodeRecord6 node, Value.str value] =
    (do return Value.unit (← js_dom.Element.set_text node value))
  filters : ∀ filter, resolve "TodoMvcModel.view.select_filters" [encodeEnum0 filter] =
    (do return Value.unit (← view.select_filters filter))
  first : ∀ node, resolve "TodoMvcModel.js_dom.Element.first_element_child" [encodeRecord6 node] =
    (do return encodeOptionRecord6 (← js_dom.Element.first_element_child node))
  rows : ∀ editing rows list candidate cursor, resolve "TodoMvcModel.view.render_loop"
    [Value.optionalU32 editing, encodeVector (.record 2) encodeRecord2 rows, encodeRecord6 list,
      encodeOptionRecord6 candidate, Value.uint cursor] =
    (do return encodeOptionRecord6 (← view.render_loop editing rows list candidate cursor))
  remove : ∀ candidate, resolve "TodoMvcModel.view.remove_remaining" [encodeOptionRecord6 candidate] =
    (do return Value.unit (← view.remove_remaining candidate))

def rest : Tree :=
  match program18 with
  | .bind _ _ next => next
  | other => other

theorem original_render_body :
    program18 = .bind (.record 8) (.call "TodoMvcModel.todo.view" [.param 0]) rest := rfl

private theorem zeroWord : U32.ofNatCore 0 (by decide) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  scalar_tac

private theorem oneWord : U32.ofNatCore 1 (by decide) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem after_view_matches (resolve : CallResolver) (callees : Callees resolve)
    (model : todo.Model) (page : todo.View) (editing : Option U32) :
    evalCalls resolve [encodeRecord1 model, Value.optionalU32 editing] [encodeRecord8 page] rest =
      (do return Value.unit (← afterView page editing)) := by
  simp [rest, program18, evalCalls, evalArguments, evalExpr, evalCondition, encodeRecord8,
    equalValues, Option.bind, Bool.beq_eq_decide_eq, Aeneas.Std.bind_tc_eq, Aeneas.Std.pure_tc_eq, Aeneas.Std.bind_assoc,
    Aeneas.Std.bind_ok, afterView, zeroWord, oneWord, callees.required, callees.hidden, callees.checked,
    callees.numberText, callees.text, callees.filters, callees.first, callees.rows, callees.remove]

/-- Join the certified bounded page producer to the unchanged renderer. The
    remaining calls resolve through the same authenticated renderer table. -/
theorem render_with_owned_view (resolve : CallResolver) (callees : Callees resolve)
    (width : System.Platform.numBits = 64) (model : todo.Model)
    (dense : model.tasks.val.length ≤ U32.max) (editing : Option U32)
    (viewCallee : resolve "TodoMvcModel.todo.view" [encodeRecord1 model] =
      evalCalls ownedLoopBodies [encodeRecord1 model] [] program21) :
    evalCalls resolve [encodeRecord1 model, Value.optionalU32 editing] [] program18 =
      (do return Value.unit (← view.render model editing)) := by
  rw [original_render_body, evalCalls, source_render_split]
  have readView :
      evalCalls resolve [encodeRecord1 model, Value.optionalU32 editing] []
        (.call "TodoMvcModel.todo.view" [.param 0]) =
        resolve "TodoMvcModel.todo.view" [encodeRecord1 model] := by
    simp [evalCalls, evalArguments, evalExpr, Option.bind]
  rw [readView, viewCallee, owned_view_from_empty model width dense]
  simp only [Aeneas.Std.bind_tc_eq, Aeneas.Std.pure_tc_eq, Aeneas.Std.bind_assoc,
    Aeneas.Std.bind_ok, List.nil_append, after_view_matches resolve callees]

/-- Mount's no-save application takes the same renderer continuation. -/
theorem mount_apply_with_owned_render (parent renderer : CallResolver) (callees : Callees renderer)
    (width : System.Platform.numBits = 64) (app : App)
    (dense : app.model.tasks.val.length ≤ U32.max)
    (viewCallee : renderer "TodoMvcModel.todo.view" [encodeRecord1 app.model] =
      evalCalls ownedLoopBodies [encodeRecord1 app.model] [] program21)
    (renderCallee : parent "TodoMvcModel.view.render"
      [encodeRecord1 app.model, Value.optionalU32 app.editing] =
      evalCalls renderer [encodeRecord1 app.model, Value.optionalU32 app.editing] [] program18) :
    evalCalls parent [encodeRecord0 app, Value.boolean false] [] program5 =
      (do return Value.unit (← apply app false)) :=
  AeneasMountOwnedComposition.apply_false_source parent app
    (renderCallee.trans (render_with_owned_view renderer callees width app.model dense app.editing viewCallee))

private noncomputable def ownedRenderResolver : CallResolver :=
  fun callee arguments =>
    if callee = "TodoMvcModel.todo.view" then
      evalCalls ownedLoopBodies arguments [] program21
    else calls callee arguments

/-- Only the owned page entry is delegated. The actual frozen renderer
    callees, including both row loops, remain in the original call table. -/
theorem frozen_renderer_callees : Callees ownedRenderResolver := by
  constructor
  · intro selector
    rfl
  · intro node flag
    rfl
  · intro node flag
    rfl
  · intro node value
    rfl
  · intro node value
    rfl
  · intro filter
    simp only [ownedRenderResolver]
    change calls "TodoMvcModel.view.select_filters" [encodeEnum0 filter] = _
    simp only [calls_lookup48, callDecoder48, decodePrivateEnum0_roundtrip]
  · intro node
    rfl
  · intro editing rows list candidate cursor
    change calls "TodoMvcModel.view.render_loop"
      [Value.optionalU32 editing, encodeVector (.record 2) encodeRecord2 rows,
        encodeRecord6 list, encodeOptionRecord6 candidate, Value.uint cursor] = _
    simp only [calls_lookup50, callDecoder50, encodeRecord6, decodePrivateVectorRecord2_roundtrip,
      decodePrivateOptionalRecord6_roundtrip]
  · intro candidate
    change calls "TodoMvcModel.view.remove_remaining" [encodeOptionRecord6 candidate] = _
    simp only [calls_lookup51, callDecoder51, decodePrivateOptionalRecord6_roundtrip]

private noncomputable def ownedApplyResolver : CallResolver :=
  fun callee arguments =>
    if callee = "TodoMvcModel.view.render" then
      evalCalls ownedRenderResolver arguments [] program18
    else calls callee arguments

theorem mounted_apply_with_frozen_renderer
    (width : System.Platform.numBits = 64) (app : App)
    (dense : app.model.tasks.val.length ≤ U32.max) :
    evalCalls ownedApplyResolver [encodeRecord0 app, Value.boolean false] [] program5 =
      (do return Value.unit (← apply app false)) :=
  mount_apply_with_owned_render ownedApplyResolver ownedRenderResolver frozen_renderer_callees
    width app dense rfl rfl

open AeneasMountOwnedComposition in
noncomputable def firstOwnedRender (owned : OwnedModel) (filter : todo.Filter) : Result Value :=
  let app : App := ⟨routedModel owned filter, none, alloc.vec.Vec.new js_dom.Listener⟩
  evalCalls ownedApplyResolver [encodeRecord0 app, Value.boolean false] [] program5

open AeneasMountOwnedComposition in
theorem first_owned_render_source (width : System.Platform.numBits = 64)
    (owned : OwnedModel) (filter : todo.Filter) :
    firstOwnedRender owned filter =
      (do return Value.unit (← view.render (routedModel owned filter) none)) := by
  unfold firstOwnedRender
  rw [mounted_apply_with_frozen_renderer width _ owned.property, apply.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok]

open AeneasMountOwnedReplay AeneasMountOwnedComposition in
theorem original_mount_render_split :
    ∃ finish : todo.Model → Result App,
      mount = Aeneas.Std.bind readModel (fun input =>
        Aeneas.Std.bind (route input) (fun routed =>
          Aeneas.Std.bind view.install (fun _ =>
            Aeneas.Std.bind (view.render routed none) (fun _ => finish routed)))) := by
  refine ⟨?resume, ?same⟩
  case same =>
    rw [mount.eq_def]
    simp only [readModel, apply.eq_def, Bool.false_eq_true, ↓reduceIte,
      Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
    rfl

open AeneasMountOwnedReplay AeneasMountOwnedComposition in
theorem mount_owned_render_cut (width : System.Platform.numBits = 64)
    (readOwned : Result OwnedModel)
    (storageCut : Aeneas.Std.bind readOwned (fun owned => .ok owned.val) = readModel) :
    ∃ finish : todo.Model → Result App,
      mount = Aeneas.Std.bind readOwned (fun owned =>
        Aeneas.Std.bind routeFilter (fun filter =>
          let routed := routedModel owned filter
          Aeneas.Std.bind view.install (fun _ =>
            Aeneas.Std.bind (view.render routed none) (fun _ => finish routed)))) ∧
      ∀ (owned : OwnedModel) (filter : todo.Filter),
        let routed := routedModel owned filter
        let app : App := ⟨routed, none, alloc.vec.Vec.new js_dom.Listener⟩
        evalCalls ownedApplyResolver [encodeRecord0 app, Value.boolean false] [] program5 =
          (do return Value.unit (← view.render routed none)) := by
  obtain ⟨finish, source⟩ := original_mount_render_split
  refine ⟨finish, ?_, ?_⟩
  · rw [source, ← storageCut]
    simp only [route_scalar_hosts, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    rfl
  · intro owned filter
    exact first_owned_render_source width owned filter

#print axioms source_render_split
#print axioms original_render_body
#print axioms after_view_matches
#print axioms render_with_owned_view
#print axioms mount_apply_with_owned_render
#print axioms frozen_renderer_callees
#print axioms mounted_apply_with_frozen_renderer
#print axioms first_owned_render_source
#print axioms original_mount_render_split
#print axioms mount_owned_render_cut
end AeneasMountRenderContinuation
