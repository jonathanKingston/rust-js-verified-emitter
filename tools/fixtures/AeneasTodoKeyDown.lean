import AeneasTodoEventPrefix
import AeneasBorrowedText

set_option Aeneas.customDoElab false

namespace AeneasTodoKeyDown
open Aeneas.Std TodoMvcModel

structure Hooks where
  matchesEdit : js_dom.Event → Str → Result Bool
  key : js_dom.Event → Result String
  borrow : String → Result Str
  compare : Str → Str → Result Bool
  prevent : js_dom.Event → Result Unit
  finish : App → js_dom.Event → Bool → Result App

def runKeyboard (hooks : Hooks) (app : App) (event : js_dom.Event) : Result App := do
  match app.editing with
  | none => .ok app
  | some _ =>
    let matched ← hooks.matchesEdit event (toStr ".edit")
    if matched then
      let key ← hooks.key event
      let keyView ← hooks.borrow key
      let enter ← hooks.compare keyView (toStr "Enter")
      if enter then
        hooks.prevent event
        hooks.finish app event true
      else
        let escape ← hooks.compare keyView (toStr "Escape")
        if escape then
          hooks.prevent event
          hooks.finish app event false
        else .ok app
    else .ok app

noncomputable def original : Hooks where
  matchesEdit := «matches»
  key := js_dom.Event.key
  borrow := AeneasBorrowedText.borrowOwned
  compare := js_dom.text_eq
  prevent := js_dom.Event.prevent_default
  finish := finish_edit

theorem keydown_tag : (Discriminant.read_discriminant Action.KeyDown : U32) = 5#u32 := rfl

theorem source_keyboard (app : App) (event : js_dom.Event) :
    keyboard app event = runKeyboard original app event := by
  rw [keyboard.eq_def, runKeyboard]
  cases app with
  | mk model editing listeners => cases editing <;> simp [original, alloc.string.String.as_str, bind_tc_eq]

theorem source_keydown (app : App) (handle : U32) :
    on_event app 5#u32 handle = runKeyboard original app { raw := handle } := by
  rw [← keydown_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  exact source_keyboard app { raw := handle }

-- The suffix stays opaque here. These four calls retain the nominal Event handle
-- or the byte view from the checked owned String link.
theorem closest_checked (event : js_dom.Event) :
    js_dom.Event.closest event (toStr ".edit") = (do
      let raw ← js_dom.dom_closest event.raw (toStr ".edit")
      js_dom.optional_element raw) := rfl

theorem key_checked (event : js_dom.Event) :
    original.key event = js_dom.dom_key event.raw := rfl

theorem compare_checked (left right : Str) :
    original.compare left right = js_dom.dom_text_eq left right := rfl

theorem prevent_checked (event : js_dom.Event) :
    original.prevent event = js_dom.dom_prevent_default event.raw := rfl

theorem borrow_key_bytes (key : String) (view : Str) (read : original.borrow key = .ok view) :
    view.val.map (fun byte => byte.val) = key.toByteArray.toList.map UInt8.toNat :=
  AeneasBorrowedText.borrowOwned_bytes read

theorem no_edit_no_host (hooks : Hooks) (app : App) (event : js_dom.Event)
    (inactive : app.editing = none) : runKeyboard hooks app event = .ok app := by
  rw [runKeyboard, inactive]

theorem no_matching_element (hooks : Hooks) (app : App) (event : js_dom.Event) (id : U32)
    (active : app.editing = some id) (unmatched : hooks.matchesEdit event (toStr ".edit") = .ok false) :
    runKeyboard hooks app event = .ok app := by
  simp [runKeyboard, active, unmatched]

-- A completed prefix either returns the unmodified App or reaches the first
-- prevent_default/finish_edit boundary, exposing its Boolean save argument.
theorem key_handoff (hooks : Hooks) (app : App) (event : js_dom.Event) (id : U32)
    (owned : String) (view : Str) (enter escape : Bool)
    (active : app.editing = some id) (matched : hooks.matchesEdit event (toStr ".edit") = .ok true)
    (read : hooks.key event = .ok owned) (borrowed : hooks.borrow owned = .ok view)
    (first : hooks.compare view (toStr "Enter") = .ok enter)
    (second : enter = false → hooks.compare view (toStr "Escape") = .ok escape) :
    runKeyboard hooks app event =
      if enter then Aeneas.Std.bind (hooks.prevent event) fun () => hooks.finish app event true
      else if escape then Aeneas.Std.bind (hooks.prevent event) fun () => hooks.finish app event false
      else .ok app := by
  cases enter <;> simp [runKeyboard, active, matched, read, borrowed, first, second, bind_tc_eq]

theorem key_failure_stops (hooks : Hooks) (app : App) (event : js_dom.Event) (id : U32)
    (error : Error) (active : app.editing = some id)
    (matched : hooks.matchesEdit event (toStr ".edit") = .ok true) (failed : hooks.key event = .fail error) :
    runKeyboard hooks app event = .fail error := by
  simp [runKeyboard, active, matched, failed]

-- Competing failures are ordered by the original bind, before either save flag
-- can enter finish_edit.
theorem prevent_failure_stops (hooks : Hooks) (app : App) (event : js_dom.Event) (save : Bool)
    (error : Error) (failed : hooks.prevent event = .fail error) :
    Aeneas.Std.bind (hooks.prevent event) (fun () => hooks.finish app event save) = .fail error := by
  simp [failed]

#print axioms source_keydown
#print axioms closest_checked
#print axioms key_checked
#print axioms compare_checked
#print axioms prevent_checked
#print axioms borrow_key_bytes
#print axioms no_edit_no_host
#print axioms no_matching_element
#print axioms key_handoff
#print axioms key_failure_stops
#print axioms prevent_failure_stops

end AeneasTodoKeyDown

#eval IO.println "Checked original KeyDown prefix and the exact finish_edit handoff"
