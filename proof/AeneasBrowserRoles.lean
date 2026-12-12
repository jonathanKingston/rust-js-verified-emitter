/- Read the checked function applications from the actual nine roots. Tags are
module-local declaration identities; an externally supplied callback name,
event string or DOM handle cannot stand in for a function expression. -/
import AeneasNamedCallbacks

open Lean Elab Command
namespace BrowserRoles

private def sourceName (n : Name) : CommandElabM String := do
  let .str `TodoMvcModel leaf := n | throwError "foreign handler declaration {n}"
  let .defnInfo _ ← getConstInfo n | throwError "missing defined application role {n}"
  return leaf

private def extract (site : NamedWitness.Target) : CommandElabM Json := do
  let ["todomvc", leaf] := site.name | throwError "foreign event target"
  let ref := Name.str `TodoMvcModel leaf
  let .defnInfo info ← getConstInfo ref | throwError "target body required"
  let .lam _ (.const ``TodoMvcModel.App []) (.lam _ (.const ``TodoMvcModel.js_dom.Event [])
    body .default) .default := info.value | throwError "unexpected callback parameters"
  if ref == ``TodoMvcModel.on_hash_change then
    -- NamedWitness.hash proves the state projection, reset and false flag.
    let ids := body.getUsedConstants
    unless ids.contains ``TodoMvcModel.route && ids.contains ``TodoMvcModel.apply do
      throwError "missing state update or observation"
    return Json.mkObj [("update", toJson (← sourceName ``TodoMvcModel.route)),
      ("observe",toJson (← sourceName ``TodoMvcModel.apply)), ("flag",toJson false)]
  let .const f [] := body.getAppFn | throwError "expected a named callee"
  let flag ← match body.getAppArgs.toList with
    | [.bvar 1, .bvar 0] => pure Json.null
    | [.bvar 1, .bvar 0, .const ``Bool.true []] => pure (toJson true)
    | [.bvar 1, .bvar 0, .const ``Bool.false []] => pure (toJson false)
    | _ => throwError "incorrect handler forwarding arguments"
  return Json.mkObj [("callee",toJson (← sourceName f)),("flag",flag)]

-- Include the callback bodies separately. Through the private token
-- projection they need not be transitive dependencies of the constructor.
private def checkImports (sites : Array NamedWitness.Target) : CommandElabM Unit := do
  let roots := #[``TodoMvcModel.mount, ``TodoMvcModel.unmount] ++ sites.map fun site =>
    Name.str `TodoMvcModel site.name.getLast!
  let mut actual : Array Name := #[]
  for fn in roots do
    for ax in (← collectAxioms fn) do
      if !actual.contains ax then actual := actual.push ax
  let approved := #[``propext, ``Classical.choice, ``Quot.sound,
    ``TodoMvcModel.alloc.str.Str.replace, ``TodoMvcModel.alloc.string.String.as_str,
    ``TodoMvcModel.alloc.string.String.new, ``TodoMvcModel.alloc.vec.Vec.remove,
    ``TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    ``TodoMvcModel.alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add,
    ``TodoMvcModel.core.str.Str.is_empty, ``TodoMvcModel.core.str.Str.split_once,
    ``TodoMvcModel.core.str.Str.strip_prefix, ``TodoMvcModel.core.str.Str.strip_suffix,
    ``TodoMvcModel.core.str.Str.trim, ``TodoMvcModel.dom_event_function,
    ``TodoMvcModel.js_dom.dom_add_event_listener, ``TodoMvcModel.js_dom.dom_remove_event_listener,
    ``TodoMvcModel.js_dom.dom_append, ``TodoMvcModel.js_dom.dom_attribute,
    ``TodoMvcModel.js_dom.dom_create, ``TodoMvcModel.js_dom.dom_first_child,
    ``TodoMvcModel.js_dom.dom_focus, ``TodoMvcModel.js_dom.dom_get_id,
    ``TodoMvcModel.js_dom.dom_hash, ``TodoMvcModel.js_dom.dom_hidden,
    ``TodoMvcModel.js_dom.dom_html, ``TodoMvcModel.js_dom.dom_id,
    ``TodoMvcModel.js_dom.dom_insert_before, ``TodoMvcModel.js_dom.dom_local_storage,
    ``TodoMvcModel.js_dom.dom_next_sibling, ``TodoMvcModel.js_dom.dom_number_text,
    ``TodoMvcModel.js_dom.dom_query, ``TodoMvcModel.js_dom.dom_remove,
    ``TodoMvcModel.js_dom.dom_scroll_into_view_with_options,
    ``TodoMvcModel.js_dom.dom_set_checked, ``TodoMvcModel.js_dom.dom_set_value,
    ``TodoMvcModel.js_dom.dom_storage_get_item, ``TodoMvcModel.js_dom.dom_storage_set_item,
    ``TodoMvcModel.js_dom.dom_text, ``TodoMvcModel.js_dom.dom_text_eq,
    ``TodoMvcModel.js_dom.dom_prevent_default, ``TodoMvcModel.js_dom.dom_value,
    ``TodoMvcModel.js_dom.dom_checked, ``TodoMvcModel.js_dom.dom_closest,
    ``TodoMvcModel.js_dom.dom_key, ``TodoMvcModel.js_dom.dom_keyboard_event]
  unless actual.size == approved.size && approved.all actual.contains do
    throwError "application dependency closure differs from authorized imports: {actual}"

run_cmd do
  let some path ← IO.getEnv "AENEAS_NAMED_SITES" | throwError "missing checked sites"
  let raw ← IO.FS.readBinFile path
  let some text := String.fromUTF8? raw | throwError "site encoding"
  let .ok (sites : NamedWitness.Source) := Json.parse text >>= fromJson? | throwError "site document"
  unless (toJson sites).compress.toUTF8 == raw do throwError "noncanonical site bytes"
  checkImports sites.sites
  let handlers ← sites.sites.mapM extract
  let roles := Json.mkObj [("registrations", toJson sites), ("handlers", Json.arr handlers),
    ("create",toJson (← sourceName ``TodoMvcModel.load)),
    ("update",toJson (← sourceName ``TodoMvcModel.route)),
    ("observe",toJson (← sourceName ``TodoMvcModel.apply))]
  if let some file ← IO.getEnv "AENEAS_APP_ROLES" then
    let bytes ← IO.FS.readBinFile file
    let some submitted := String.fromUTF8? bytes | throwError "invalid role encoding"
    unless submitted.toUTF8 == bytes do throwError "invalid role bytes"
    elabCommand (← `(command| theorem exactRoles :
      $(quote submitted) = $(quote roles.compress) := by rfl))
    IO.println "checked application role bytes"
  else
    IO.println ("application-roles " ++ roles.compress)
end BrowserRoles
