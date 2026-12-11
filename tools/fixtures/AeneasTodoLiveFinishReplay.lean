import AeneasTodoFocusOut
import AeneasTodoKeyDown

set_option Aeneas.customDoElab false

namespace AeneasTodoLiveFinishReplay
open Lean Elab Command Aeneas.Std TodoMvcModel

run_cmd do
  let role := Json.mkObj [
    ("format", toJson "aeneas-live-finish-keyboard-v1"),
    ("root", toJson (``on_event).toString),
    ("focusTag", toJson ((Discriminant.read_discriminant Action.FocusOut : U32).val)),
    ("keyTag", toJson ((Discriminant.read_discriminant Action.KeyDown : U32).val)),
    ("saveOnFocusOut", toJson true),
    ("finish", toJson (``finish_edit).toString),
    ("keyboard", toJson (``keyboard).toString),
    ("target", toJson (``target_id).toString),
    ("matches", toJson (``TodoMvcModel.«matches»).toString),
    ("closest", toJson (``js_dom.Event.closest).toString),
    ("edit", toJson (``todo.edit).toString),
    ("apply", toJson (``TodoMvcModel.apply).toString),
    ("valueHost", toJson (``js_dom.dom_value).toString),
    ("keyHost", toJson (``js_dom.dom_key).toString),
    ("compareHost", toJson (``js_dom.dom_text_eq).toString),
    ("preventHost", toJson (``js_dom.dom_prevent_default).toString),
    ("editSelector", toJson ".edit"),
    ("keys", toJson (["Enter", "Escape"] : List String))]
  let header := "{\"role\":" ++ role.compress ++ ",\"artifacts\":"
  elabCommand (← `(def $(mkIdent `roleHeader) : String := $(quote header)))
  liftIO <| IO.FS.writeFile "finish-role-header.json-fragment" header

def document (artifacts : String) : String := roleHeader ++ artifacts ++ "}\n"

#print axioms AeneasTodoFocusOut.source_focusout
#print axioms AeneasTodoFocusOut.source_finish_edit
#print axioms AeneasTodoFocusOut.save_handoff
#print axioms AeneasTodoFocusOut.cancel_skips_value_and_edit
#print axioms AeneasTodoKeyDown.source_keydown
#print axioms AeneasTodoKeyDown.key_handoff
#print axioms AeneasTodoKeyDown.prevent_failure_stops

end AeneasTodoLiveFinishReplay
