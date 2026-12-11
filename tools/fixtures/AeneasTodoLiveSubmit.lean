import AeneasTodoEventPrefix
import AeneasTodoSubmitSource
import AeneasBorrowedText

set_option Aeneas.customDoElab false

namespace AeneasTodoLiveSubmit
open Aeneas.Std TodoMvcModel

theorem submit_tag : (Discriminant.read_discriminant Action.Submit : U32) = 0#u32 := rfl

theorem original_submit (app : App) (raw : U32) :
    on_event app 0#u32 raw = TodoMvcModel.add app { raw } := by
  rw [← submit_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  rfl

theorem selector_bytes : (Slice.val TodoSubmitSource.fieldSelector).map (fun byte => byte.val) =
    [46, 110, 101, 119, 45, 116, 111, 100, 111] := by
  unfold TodoSubmitSource.fieldSelector
  rw [AeneasBorrowedText.toStr_values]
  decide +kernel

theorem original_query (selector : Str) : view.required selector = (do
    let element ← js_dom.query selector
    match element with
    | none => .fail .panic
    | some handle => .ok handle) := rfl

theorem query_root (selector : Str) : js_dom.query selector = (do
    let found ← js_dom.dom_query 0#u32 selector
    js_dom.optional_element found) := rfl

open Lean Elab Command in
run_cmd do
  let role := Json.mkObj [
    ("format", toJson "aeneas-live-submit-v1"),
    ("root", toJson (``on_event).toString),
    ("tag", toJson ((Discriminant.read_discriminant Action.Submit : U32).val)),
    ("caller", toJson (``TodoMvcModel.add).toString),
    ("app", toJson (``App).toString),
    ("model", toJson (``todo.Model).toString),
    ("row", toJson (``todo.Task).toString),
    ("prevent", toJson (``js_dom.dom_prevent_default).toString),
    ("required", toJson (``view.required).toString),
    ("query", toJson (``js_dom.dom_query).toString),
    ("value", toJson (``js_dom.dom_value).toString),
    ("append", toJson (``todo.add).toString),
    ("clear", toJson (``js_dom.dom_set_value).toString),
    ("apply", toJson (``apply).toString),
    ("selector", toJson (".new-todo".toUTF8.data.map UInt8.toNat))]
  let header := "{\"role\":" ++ role.compress ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `roleHeader) : String := $(quote header)))
  liftIO <| IO.FS.writeFile "submit-role-header.json-fragment" header

def document (artifacts : String) : String := roleHeader ++ artifacts ++ "}\n"

#print axioms original_submit
#print axioms selector_bytes
#print axioms original_query
#print axioms query_root
#print axioms TodoSubmitSource.changed_submit_order
#print axioms TodoSubmitSource.checked_owned_append_uses_original_task

end AeneasTodoLiveSubmit
