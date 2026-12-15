/- Authenticates the current registration prefix and named targets against
   the checked callback projection. JSON and DOM operations are imports at
   this stage. This grants no authority to execute opaque code. -/
import TodoDom
import Lean

open Aeneas Aeneas.Std Result Error TodoMvcModel
namespace NamedWitness
noncomputable section

theorem makeFunction (t : Std.U32) : event_function t = dom_event_function t := by rfl

theorem element (e : js_dom.Element) (k : Str) (l : js_dom.Function) :
    js_dom.Element.add_event_listener_with_callback e k l =
    js_dom.dom_add_event_listener e.raw k l.raw := by rfl

theorem global (w : js_dom.Window) (k : Str) (l : js_dom.Function) :
    js_dom.Window.add_event_listener_with_callback w k l =
    js_dom.dom_add_event_listener w.raw k l.raw := by rfl

theorem listenStep (app : App) (root : js_dom.Element) (kind : Str) (t : Std.U32) :
    listen app root kind t = (do
      let listener ← event_function t
      let r ← js_dom.Element.add_event_listener_with_callback root kind listener
      view.done r
      let v ← alloc.vec.Vec.push app.listeners listener
      ok { app with listeners := v }) := by rfl

def register (root : js_dom.Element) (last : Str × Std.U32) :
    List (Str × Std.U32) → App → Result App
  | [], app => do
    let listener ← event_function last.2
    let w ← window
    let r ← js_dom.Window.add_event_listener_with_callback w last.1 listener
    view.done r
    let v ← alloc.vec.Vec.push app.listeners listener
    ok { app with listeners := v }
  | (k,t) :: tail, app => do
    let next ← listen app root k t
    register root last tail next

def start (focus selector : Str) (initial : List (Str × Std.U32)) (last : Str × Std.U32) :
    Result App := do
  let m ← load
  let data ← route m
  let app : App := { model := data, editing := none, listeners := alloc.vec.Vec.new js_dom.Function }
  view.install
  TodoMvcModel.apply app false
  let e ← view.required focus
  let result ← js_dom.Element.focus e
  view.done result
  let node ← view.required selector
  register node last initial app

theorem submit : on_submit = add := by rfl
theorem changeTarget : on_change = change := by rfl
theorem clickTarget : on_click = click := by rfl
theorem doubleClick : on_double_click = begin_edit := by rfl
theorem focusOut (a : App) (e : js_dom.Event) :
    on_focus_out a e = finish_edit a e true := by rfl
theorem keyDown : on_key_down = keyboard := by rfl
theorem hash (a : App) (e : js_dom.Event) : on_hash_change a e = (do
    let m ← route a.model
    TodoMvcModel.apply { a with model := m, editing := none } false
    ok { a with model := m, editing := none }) := by rfl

end

open Lean
structure Target where
  factory : Bool
  kind : String
  «name» : List String
  target : Nat
  deriving FromJson, ToJson

structure Source where
  focus : String
  root : String
  sites : Array Target
  deriving FromJson, ToJson

open Lean Elab Command in
run_cmd do
  let some file ← IO.getEnv "AENEAS_NAMED_SITES" | throwError "missing named sites"
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throwError "invalid witness encoding"
  let .ok (desc : Source) := Json.parse text >>= fromJson? | throwError "invalid named schedule"
  let canonical := (toJson desc).compress
  unless text.toUTF8 == bytes do throwError "invalid witness bytes"
  elabCommand (← `(command| theorem exactBytes : $(quote text) = $(quote canonical) := by rfl))
  let roles := #["on_submit","on_change","on_click","on_double_click","on_focus_out",
                 "on_key_down","on_hash_change"]
  unless desc.sites.size == roles.size do throwError "wrong registration count"
  let entries ← desc.sites.mapIdxM fun i site => do
    unless site.name == ["todomvc", roles[i]!] && site.factory == (i + 1 == roles.size) do
      throwError "wrong target or receiver at registration {i}"
    let .defnInfo _ ← getConstInfo (.str `TodoMvcModel roles[i]!) |
      throwError "missing callback definition"
    let tag := Syntax.mkNumLit (toString site.target)
    `(term| (Aeneas.Std.toStr $(quote site.kind), Aeneas.Std.U32.ofNat $tag:num (by decide)))
  let regular := entries.extract 0 (entries.size - 1)
  let last := entries.back!
  elabCommand (← `(command| theorem exactMount :
    TodoMvcModel.mount = start (Aeneas.Std.toStr $(quote desc.focus))
      (Aeneas.Std.toStr $(quote desc.root)) [$regular,*] $last := by rfl))
  IO.println "ordered callback source, forwarders, targets and bytes checked"
end NamedWitness
