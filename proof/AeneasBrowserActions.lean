/- The pure equations pin the callback control flow and the post-call state
used by the application. Live effects and failure prefixes are checked from
the original borrow witness and the differential browser histories. -/
import TodoDom
open Aeneas Aeneas.Std Result TodoMvcModel

namespace BrowserActions
noncomputable section

theorem findNode (e : js_dom.Event) (selector : Str) :
    closest e selector = (do
      let result ← js_dom.Event.closest e selector
      match result with
      | core.result.Result.Ok found => ok found
      | core.result.Result.Err _ => ok none) := by rfl

theorem target (e : js_dom.Event) :
    target_id e = (do
      let node ← closest e (toStr "li[data-id]")
      match node with
      | none => ok none
      | some field =>
        let id ← js_dom.Element.data_id field
        if id = 0#u32 then ok none else ok (some id)) := by rfl

theorem matched (e : js_dom.Event) (selector : Str) :
    «matches» e selector = (do
      let node ← closest e selector
      match node with
      | none => ok false
      | some _ => ok true) := by rfl

theorem submit (a : App) (e : js_dom.Event) : add a e = (do
    js_dom.Event.prevent_default e
    let field ← view.required (toStr ".new-todo")
    let title ← js_dom.Element.value field
    let text ← alloc.string.String.as_str title
    let (changed, model) ← todo.add a.model text
    if changed then
      js_dom.Element.set_value field (toStr "")
      TodoMvcModel.apply {a with model} true
      ok {a with model}
    else ok {a with model}) := by rfl

theorem toggle (a : App) (e : js_dom.Event) : change a e = (do
    let all ← closest e (toStr ".toggle-all")
    match all with
    | none =>
      let single ← «matches» e (toStr ".toggle")
      if single then
        let selected ← target_id e
        let (next, changed) ← match selected with
          | none => ok (a,false)
          | some id => do
            let (dirty, model) ← todo.toggle a.model id
            ok ({a with model},dirty)
        TodoMvcModel.apply next changed
        ok next
      else ok a
    | some field =>
      let checked ← js_dom.Element.checked field
      let (changed, model) ← todo.set_all a.model checked
      TodoMvcModel.apply {a with model} changed
      ok {a with model}) := by rfl

theorem remove (a : App) (e : js_dom.Event) : click a e = (do
    let clear ← «matches» e (toStr ".clear-completed")
    if clear then
      let (changed, model) ← todo.clear_completed a.model
      TodoMvcModel.apply {a with model} changed
      ok {a with model}
    else
      let destroy ← «matches» e (toStr ".destroy")
      if destroy then
        let selected ← target_id e
        let (next, changed) ← match selected with
          | none => ok (a,false)
          | some id => do
            let (dirty, model) ← todo.remove a.model id
            ok ({a with model},dirty)
        TodoMvcModel.apply next changed
        ok next
      else ok a) := by rfl

theorem beginEdit (a : App) (e : js_dom.Event) : begin_edit a e = (do
    let label ← «matches» e (toStr ".todo-list label")
    if label then
      let editing ← target_id e
      TodoMvcModel.apply {a with editing} false
      ok {a with editing}
    else ok a) := by rfl

theorem finishEdit (a : App) (e : js_dom.Event) (commit : Bool) :
    finish_edit a e commit = (do
      match a.editing with
      | none => ok a
      | some id =>
        let selected ← target_id e
        let same ← match selected with
          | none => ok false
          | some t => ok (t = id)
        if same then
          let input ← closest e (toStr ".edit")
          match input with
          | none => ok a
          | some field =>
            let (model, changed) ← if commit then do
                let title ← js_dom.Element.value field
                let text ← alloc.string.String.as_str title
                let (dirty, updated) ← todo.edit a.model id text
                ok (updated,dirty)
              else ok (a.model,false)
            TodoMvcModel.apply {a with model, editing := none} changed
            ok {a with model, editing := none}
        else ok a) := by rfl

theorem key (a : App) (e : js_dom.Event) : keyboard a e = (do
    let (editing, active) ← match a.editing with
      | none => ok (none,false)
      | some _ => ok (a.editing,true)
    if active then
      let field ← «matches» e (toStr ".edit")
      if field then
        let receiver ← js_dom.Event.dyn_ref_keyboard_event e
        match receiver with
        | none => ok {a with editing}
        | some event =>
          let key ← js_dom.KeyboardEvent.key event
          let text ← alloc.string.String.as_str key
          let commit ← js_dom.text_eq text (toStr "Enter")
          if commit then
            js_dom.Event.prevent_default e
            finish_edit {a with editing} e true
          else
            let cancel ← js_dom.text_eq text (toStr "Escape")
            if cancel then
              js_dom.Event.prevent_default e
              finish_edit {a with editing} e false
            else ok {a with editing}
      else ok {a with editing}
    else ok {a with editing}) := by rfl

theorem updateFilter (model : todo.Model) : route model = (do
    let hash ← js_dom.hash
    let filter ← match hash with
      | core.result.Result.Ok value => do
        let s ← alloc.string.String.as_str value
        let active ← js_dom.text_eq s (toStr "#/active")
        if active then ok todo.Filter.Active
        else
          let completed ← js_dom.text_eq s (toStr "#/completed")
          if completed then ok todo.Filter.Completed else ok todo.Filter.All
      | core.result.Result.Err _ => ok todo.Filter.All
    todo.set_filter model filter) := by rfl

end
end BrowserActions
run_cmd IO.println "checked revised callback action equations"
