import AeneasTodoClick
import AeneasTodoKeyDown

set_option Aeneas.customDoElab false

namespace AeneasTodoFocusOut
open Aeneas.Std TodoMvcModel

structure Hooks where
  pickId : js_dom.Event → Result (Option U32)
  closest : js_dom.Event → Str → Result (Option js_dom.Element)
  value : js_dom.Element → Result String
  borrow : String → Result Str
  edit : todo.Model → U32 → Str → Result (Bool × todo.Model)
  apply : App → Bool → Result Unit

def withEditingField (hooks : Hooks) (app : App) (event : js_dom.Event)
    (next : U32 → js_dom.Element → Result App) : Result App :=
  match app.editing with
  | none => .ok app
  | some id =>
    Aeneas.Std.bind (hooks.pickId event) fun target =>
      let same : Result Bool := match target with
        | none => .ok false
        | some candidate => .ok (candidate = id)
      Aeneas.Std.bind same fun sameRow =>
        if sameRow then
          Aeneas.Std.bind (hooks.closest event (toStr ".edit")) fun field =>
            match field with
            | none => .ok app
            | some selected => next id selected
        else .ok app

def finish (hooks : Hooks) (app : App) (save : Bool) (id : U32) (field : js_dom.Element) : Result App :=
  let changedModel :=
    if save then
      Aeneas.Std.bind (hooks.value field) fun title =>
        Aeneas.Std.bind (hooks.borrow title) fun view =>
          Aeneas.Std.bind (hooks.edit app.model id view)
            (Aeneas.Std.uncurry fun changed model => .ok (model, changed))
    else .ok (app.model, false)
  Aeneas.Std.bind changedModel (Aeneas.Std.uncurry fun model changed =>
    let closed := { app with model, editing := none }
    Aeneas.Std.bind (hooks.apply closed changed) fun _ => .ok closed)

noncomputable def original : Hooks where
  pickId := AeneasTodoClick.targetId js_dom.Event.closest js_dom.Element.id
  closest := js_dom.Event.closest
  value := js_dom.Element.value
  borrow := AeneasBorrowedText.borrowOwned
  edit := todo.edit
  apply := TodoMvcModel.apply

theorem source_finish_edit (app : App) (event : js_dom.Event) (save : Bool) :
    finish_edit app event save = withEditingField original app event (finish original app save) := by
  rw [finish_edit.eq_def]
  simp only [withEditingField, finish, original, AeneasTodoClick.target_id_exact, alloc.string.String.as_str]
  rfl

theorem focusout_tag : (Discriminant.read_discriminant Action.FocusOut : U32) = 4#u32 := rfl

theorem source_focusout (app : App) (handle : U32) :
    on_event app 4#u32 handle = withEditingField original app { raw := handle } (finish original app true) := by
  rw [← focusout_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  exact source_finish_edit app { raw := handle } true

theorem value_binding (field : js_dom.Element) :
    js_dom.Element.value field = js_dom.dom_value field.raw := rfl

theorem no_edit_noop (hooks : Hooks) (app : App) (event : js_dom.Event)
    (next : U32 → js_dom.Element → Result App) (inactive : app.editing = none) :
    withEditingField hooks app event next = .ok app := by
  simp [withEditingField, inactive]

theorem wrong_or_absent_row_noop (hooks : Hooks) (app : App) (event : js_dom.Event)
    (next : U32 → js_dom.Element → Result App) (id : U32) (target : Option U32)
    (editing : app.editing = some id) (selected : hooks.pickId event = .ok target) (wrong : target ≠ some id) :
    withEditingField hooks app event next = .ok app := by
  cases target <;> simp_all [withEditingField]

theorem right_row_reads_exact_optional_input (hooks : Hooks) (app : App) (event : js_dom.Event)
    (next : U32 → js_dom.Element → Result App) (id : U32)
    (editing : app.editing = some id) (selected : hooks.pickId event = .ok (some id)) :
    withEditingField hooks app event next =
      Aeneas.Std.bind (hooks.closest event (toStr ".edit"))
        (fun field => match field with | none => .ok app | some field => next id field) := by
  simp [withEditingField, editing, selected]

theorem cancel_skips_value_and_edit (hooks : Hooks) (app : App) (id : U32) (field : js_dom.Element) :
    finish hooks app false id field =
      Aeneas.Std.bind (hooks.apply { app with editing := none } false) (fun _ => .ok { app with editing := none }) := by
  simp [finish, Aeneas.Std.uncurry]

-- Successful value/borrow hands the original selected id and exact borrowed
-- view to edit. Only after it returns a Model does the functional App close.
theorem save_handoff (hooks : Hooks) (app : App) (id : U32) (field : js_dom.Element) (title : String) (view : Str)
    (read : hooks.value field = .ok title) (borrowed : hooks.borrow title = .ok view) :
    finish hooks app true id field =
      Aeneas.Std.bind (hooks.edit app.model id view) (fun changedModel =>
        let (changed, model) := changedModel
        let closed := { app with model, editing := none }
        Aeneas.Std.bind (hooks.apply closed changed) fun _ => .ok closed) := by
  simp [finish, read, borrowed, Aeneas.Std.uncurry]

theorem value_error_stops_before_mutation (hooks : Hooks) (app : App) (id : U32) (field : js_dom.Element)
    (error : Error) (failed : hooks.value field = .fail error) :
    finish hooks app true id field = .fail error := by
  simp [finish, failed]

#print axioms source_finish_edit
#print axioms source_focusout
#print axioms value_binding
#print axioms no_edit_noop
#print axioms wrong_or_absent_row_noop
#print axioms right_row_reads_exact_optional_input
#print axioms cancel_skips_value_and_edit
#print axioms save_handoff
#print axioms value_error_stops_before_mutation

end AeneasTodoFocusOut

#eval IO.println "Checked original FocusOut and selected save/cancel mutation boundaries"
