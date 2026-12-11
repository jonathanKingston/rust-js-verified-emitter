import TodoDomLinked

set_option Aeneas.customDoElab false

namespace AeneasTodoBeginEdit
open Aeneas.Std TodoMvcModel

theorem matches_from_closest (event : js_dom.Event) (selector : Str) :
    TodoMvcModel.«matches» event selector = (do
      let selected ← js_dom.Event.closest event selector
      match selected with | none => .ok false | some _ => .ok true) := by
  rw [TodoMvcModel.«matches».eq_def]
  simp only [bind_tc_eq]
  congr 1

theorem target_id_uses_selected_node (event : js_dom.Event) :
    target_id event = (do
      let selected ← js_dom.Event.closest event (toStr "li[data-id]")
      match selected with
      | none => .ok none
      | some node =>
        let id ← js_dom.Element.id node
        if id = 0#u32 then .ok none else .ok (some id)) := by
  rw [target_id.eq_def]
  simp only [bind_tc_eq]
  congr 1

theorem source_begin_edit (app : App) (event : js_dom.Event) :
    begin_edit app event = (do
      let label ← TodoMvcModel.«matches» event (toStr ".todo-list label")
      if label then
        let id ← target_id event
        let updated := { app with editing := id }
        apply updated false
        .ok updated
      else
        .ok app) := by
  rw [begin_edit.eq_def]
  simp only [bind_tc_eq]

theorem label_miss_keeps_app (app : App) (event : js_dom.Event)
    (miss : TodoMvcModel.«matches» event (toStr ".todo-list label") = .ok false) :
    begin_edit app event = .ok app := by
  simp [source_begin_edit, miss]

theorem target_failure_precedes_apply (app : App) (event : js_dom.Event) (error : Error)
    (selected : TodoMvcModel.«matches» event (toStr ".todo-list label") = .ok true)
    (failed : target_id event = .fail error) : begin_edit app event = .fail error := by
  rw [source_begin_edit, selected]
  simp [failed]

theorem apply_observes_updated_editing (app : App) (event : js_dom.Event) (id : Option U32)
    (selected : TodoMvcModel.«matches» event (toStr ".todo-list label") = .ok true)
    (target : target_id event = .ok id) :
    begin_edit app event = (do
      apply { app with editing := id } false
      .ok { app with editing := id }) := by
  rw [source_begin_edit, selected]
  simp [target]

#print axioms matches_from_closest
#print axioms target_id_uses_selected_node
#print axioms source_begin_edit
#print axioms label_miss_keeps_app
#print axioms target_failure_precedes_apply
#print axioms apply_observes_updated_editing

end AeneasTodoBeginEdit
