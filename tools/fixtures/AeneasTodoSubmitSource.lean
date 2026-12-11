import TodoDomLinked
import AeneasVectorAppend

set_option Aeneas.customDoElab false
open Aeneas.Std TodoMvcModel
namespace TodoSubmitSource

def fieldSelector : Str := toStr ".new-todo"

theorem submit_prevent_failure (app : App) (event : js_dom.Event) (error : Error)
    (failed : js_dom.Event.prevent_default event = .fail error) : add app event = .fail error := by
  rw [add.eq_def]
  simp only [failed, bind_fail]

theorem submit_value_failure (app : App) (event : js_dom.Event) (field : js_dom.Element)
    (error : Error) (prevented : js_dom.Event.prevent_default event = .ok ())
    (required : view.required fieldSelector = .ok field)
    (failed : js_dom.Element.value field = .fail error) : add app event = .fail error := by
  rw [add.eq_def]
  change view.required (toStr ".new-todo") = .ok field at required
  simp only [prevented, required, failed, bind_ok, bind_fail]

theorem unchanged_when_no_change (app : App) (event : js_dom.Event)
    (field : js_dom.Element) (title : String) (text : Str)
    (prevented : js_dom.Event.prevent_default event = .ok ())
    (required : view.required fieldSelector = .ok field)
    (read : js_dom.Element.value field = .ok title)
    (borrowed : TodoMvcModel.alloc.string.String.as_str title = .ok text)
    (unchanged : todo.add app.model text = .ok (false, app.model)) : add app event = .ok app := by
  cases app
  rw [add.eq_def]
  change view.required (toStr ".new-todo") = .ok field at required
  simp [prevented, required, read, borrowed, unchanged, bind_ok]

theorem changed_submit_order (app : App) (event : js_dom.Event)
    (field : js_dom.Element) (title : String) (text : Str) (model : todo.Model)
    (prevented : js_dom.Event.prevent_default event = .ok ())
    (required : view.required fieldSelector = .ok field)
    (read : js_dom.Element.value field = .ok title)
    (borrowed : TodoMvcModel.alloc.string.String.as_str title = .ok text)
    (changed : todo.add app.model text = .ok (true, model)) :
    add app event = Aeneas.Std.bind (js_dom.Element.set_value field (toStr "")) fun () =>
      Aeneas.Std.bind (apply { app with model } true) fun () => .ok { app with model } := by
  rw [add.eq_def]
  change view.required (toStr ".new-todo") = .ok field at required
  simp [prevented, required, read, borrowed, changed, bind_ok]

theorem checked_owned_append_uses_original_task (model : todo.Model)
    (title : String) (room : model.tasks.val.length < U32.max) :
    (do return (← model.tasks.push {id := model.next_id, done := false, title}).val) =
      .ok (model.tasks.val ++ [{id := model.next_id, done := false, title}]) := by
  rw [AeneasVectorAppend.push_bounded _ _ room]
  simp [bind_tc_eq, bind_ok, pure_tc_eq]

#print axioms submit_prevent_failure
#print axioms submit_value_failure
#print axioms unchanged_when_no_change
#print axioms changed_submit_order
#print axioms checked_owned_append_uses_original_task
end TodoSubmitSource
