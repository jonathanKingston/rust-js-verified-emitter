/- Scoped to the generated TodoDom module. Only the ordered schedule and
   nominal roles leave this checker. The pure model does not say when the
   browser commits mutations, so the live source witness remains mandatory. -/
import TodoDom
import Lean

open Aeneas Aeneas.Std Result Error TodoMvcModel
namespace OrderedWitness
noncomputable section

theorem optional (n : Std.U32) : js_dom.optional_element n =
    (if n = 0#u32 then ok none else ok (some ⟨n⟩)) := by rfl

theorem query (s : Str) : js_dom.query_selector s = (do
    let r ← js_dom.dom_query 0#u32 s
    match r with
    | .Ok n => do
      let node ← js_dom.optional_element n
      ok (.Ok node)
    | .Err e => ok (.Err e)) := by rfl

theorem found (r : core.result.Result (Option js_dom.Element) js_dom.DomError) :
    view.found r = (match r with
    | .Ok node => ok node
    | .Err _ => fail panic) := by rfl

theorem required (s : Str) : view.required s = (do
    let r ← js_dom.query_selector s
    let o ← view.found r
    match o with
    | none => fail panic
    | some node => ok node) := by rfl

theorem consumed (r : core.result.Result Unit js_dom.DomError) :
    view.done r = (match r with
    | .Ok _ => ok ()
    | .Err _ => fail panic) := by rfl

theorem elementCall (node : js_dom.Element) (s : Str) (row : js_dom.Function) :
    js_dom.Element.remove_event_listener_with_callback node s row =
    js_dom.dom_remove_event_listener node.raw s row.raw := by rfl

theorem windowCall (w : js_dom.Window) (s : Str) (row : js_dom.Function) :
    js_dom.Window.remove_event_listener_with_callback w s row =
    js_dom.dom_remove_event_listener w.raw s row.raw := by rfl

theorem makeWindow : js_dom.window = ok (some ⟨0#u32⟩) := by rfl

theorem checkedWindow : window = (do
    let w ← js_dom.window
    match w with
    | none => fail panic
    | some value => ok value) := by rfl

theorem removeOne (a : App) (node : js_dom.Element) (s : Str) :
    unlisten a node s = (do
      let (row, rest) ← TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global a.listeners 0#usize
      let result ← js_dom.Element.remove_event_listener_with_callback node s row
      view.done result
      ok { a with listeners := rest }) := by rfl

def steps (node : js_dom.Element) (last : Str) : List Str → App → Result App
  | [], a => do
    let (row, rest) ← TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global a.listeners 0#usize
    let w ← window
    let result ← js_dom.Window.remove_event_listener_with_callback w last row
    view.done result
    ok { a with listeners := rest }
  | kind :: tail, a => do
    let next ← unlisten a node kind
    steps node last tail next

def schedule (selector : Str) (kinds : List Str) (last : Str) (a : App) : Result App := do
  let node ← view.required selector
  steps node last kinds a

end

open Lean Elab Command in
run_cmd do
  let .defnInfo body ← getConstInfo ``TodoMvcModel.unmount | throwError "expected defined root"
  let supported := #[``propext, ``Classical.choice, ``Quot.sound, ``TodoMvcModel.js_dom.dom_query,
    ``TodoMvcModel.js_dom.dom_remove_event_listener, ``TodoMvcModel.alloc.vec.Vec.remove]
  let actual ← Lean.collectAxioms ``TodoMvcModel.unmount
  unless actual.size == supported.size && actual.all supported.contains do
    throwError "unexpected external dependency {actual}"
  let layouts : List (Name × Array Name) := [(``TodoMvcModel.App, #[`model, `editing, `listeners]),
      (``TodoMvcModel.js_dom.Function, #[`raw]), (``TodoMvcModel.js_dom.Element, #[`raw]),
      (``TodoMvcModel.js_dom.Window, #[`raw])]
  layouts.forM fun layout => do
    let declName := layout.1
    unless getStructureFields (← getEnv) declName == layout.2 do
      throwError "unexpected ordered removal fields {declName}"
  let strings ← IO.mkRef (#[] : Array String)
  body.value.forEach fun e => do
    if let .lit (.strVal s) := e then strings.modify (·.push s)
  let values ← strings.get
  unless values.size >= 2 do throwError "missing selector or terminal event"
  let terms ← values.mapM fun s => `(term| Aeneas.Std.toStr $(quote s))
  let first := terms[0]!
  let finalKind := terms.back!
  let kinds := terms.extract 1 (terms.size - 1)
  -- The traversal merely proposes literals. Only definitional equality of the
  -- complete typed body authenticates their roles, order and state threading.
  elabCommand (← `(command| theorem exactRoot :
    TodoMvcModel.unmount = schedule $first [$kinds,*] $finalKind := by rfl))
  let bytes := (Json.mkObj [("selector", toJson values[0]!),
    ("initial", toJson (values.extract 1 (values.size - 1))),
    ("terminal", toJson values.back!)]).compress
  if let some file ← IO.getEnv "ORDERED_REMOVAL_WITNESS" then
    let raw ← IO.FS.readBinFile file
    let some actual := String.fromUTF8? raw | throwError "invalid witness encoding"
    unless actual.toUTF8 == raw do throwError "invalid witness bytes"
    elabCommand (← `(command| theorem exactBytes :
      $(quote actual) = $(quote bytes) := by rfl))
    IO.println "ordered-removal bytes checked"
  else
    IO.println ("ordered-removal " ++ bytes)
end OrderedWitness
