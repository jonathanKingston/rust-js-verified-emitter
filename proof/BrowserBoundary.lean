import Lean
import BrowserPlatform

namespace BrowserBoundary

inductive Wire where
  | unit
  | nat (value : Nat)
  | bool (value : Bool)
  | text (value : String)
  | null
  | array (items : List Wire)
  | object (fields : List (String × Wire))
  | other

abbrev U32 := Fin (2 ^ 32)

structure SavedTask where
  id : U32
  completed : Bool
  title : String

structure Snapshot where
  version : U32
  nextId : U32
  tasks : List SavedTask

inductive Shape where
  | unit | u32 | bool | text | snapshot | optionalSnapshot

def Shape.RustValue : Shape → Type
  | .unit => Unit
  | .u32 => U32
  | .bool => Bool
  | .text => String
  | .snapshot => Snapshot
  | .optionalSnapshot => Option Snapshot

def decodeU32 : Wire → Option U32
  | .nat value => if h : value < 2 ^ 32 then some ⟨value, h⟩ else none
  | _ => none

def decodeBool : Wire → Option Bool
  | .bool value => some value
  | _ => none

def decodeText : Wire → Option String
  | .text value => some value
  | _ => none

def decodeTask : Wire → Option SavedTask
  | .object fields => do
      let id ← fields.lookup "id" >>= decodeU32
      let completed ← fields.lookup "completed" >>= decodeBool
      let title ← fields.lookup "title" >>= decodeText
      return { id, completed, title }
  | _ => none

def decodeSnapshot : Wire → Option Snapshot
  | .object fields => do
      let version ← fields.lookup "version" >>= decodeU32
      let nextId ← fields.lookup "next_id" >>= decodeU32
      let .array items ← fields.lookup "tasks" | none
      let tasks ← items.mapM decodeTask
      return { version, nextId, tasks }
  | _ => none

def decode : (shape : Shape) → Wire → Option shape.RustValue
  | .unit, .unit => some ()
  | .unit, _ => none
  | .u32, value => decodeU32 value
  | .bool, value => decodeBool value
  | .text, value => decodeText value
  | .snapshot, value => decodeSnapshot value
  | .optionalSnapshot, .object fields => some (fields.lookup "value" >>= decodeSnapshot)
  | .optionalSnapshot, _ => some none

def validArgs : List Shape → List Wire → Bool
  | [], [] => true
  | s :: ss, v :: vs => (decode s v).isSome && validArgs ss vs
  | _, _ => false

structure Call where
  name : String
  params : List (String × Shape)
  result : Shape
  operation : BrowserPlatform.Operation

def Call.args (call : Call) : List Shape :=
  call.params.map Prod.snd

def Call.native (call : Call) : String :=
  let returnsValue := match call.result with | .unit => false | _ => true
  BrowserPlatform.render call.name (call.params.map Prod.fst) returnsValue call.operation

def checkResult (call : Call) (args : List Wire) (value : Wire) :
    Option call.result.RustValue :=
  if validArgs call.args args then decode call.result value else none

theorem call_rejects_bad_args (call : Call) (args : List Wire) (value : Wire)
    (bad : validArgs call.args args = false) :
    checkResult call args value = none := by
  simp [checkResult, bad]

theorem checked_u32_preserves_exact_value (raw : Wire) (n : U32)
    (h : decodeU32 raw = some n) : raw = .nat n.val := by
  cases raw <;> simp only [decodeU32] at h
  all_goals try contradiction
  rename_i value
  split at h
  · injection h with eq
    exact congrArg Wire.nat (congrArg Fin.val eq)
  · contradiction

theorem malformed_snapshot_recovers (fields : List (String × Wire))
    (h : (fields.lookup "value" >>= decodeSnapshot) = none) :
    decode .optionalSnapshot (.object fields) = some none := by
  change some (fields.lookup "value" >>= decodeSnapshot) = some none
  rw [h]

theorem admitted_call (call : Call) (args : List Wire) (value : Wire)
    (result : call.result.RustValue) (h : checkResult call args value = some result) :
    validArgs call.args args = true ∧ decode call.result value = some result := by
  unfold checkResult at h
  split at h
  · simp_all
  · contradiction

def calls : List Call := [
  ⟨"dom_query", [("root", .u32), ("selector", .text)], .u32,
    .expression "put((root === 0 ? document : element(root)).querySelector(selector))"⟩,
  ⟨"dom_create", [("tag", .text)], .u32,
    .expression "put(document.createElement(tag))"⟩,
  ⟨"dom_closest", [("id", .u32), ("selector", .text)], .u32,
    .statements r#"  const target = eventProperty(id, Event.prototype, "target");
  return put(target instanceof Element ? target.closest(selector) : null);"#⟩,
  ⟨"dom_html", [("id", .u32), ("html", .text)], .unit,
    .write .element "innerHTML" "html"⟩,
  ⟨"dom_text", [("id", .u32), ("text", .text)], .unit,
    .write .element "textContent" "text"⟩,
  ⟨"dom_number_text", [("id", .u32), ("number", .u32)], .unit,
    .expression "dom_text(id, String(number))"⟩,
  ⟨"dom_append", [("id", .u32), ("child", .u32)], .unit,
    .method .element "append" ["element(child)"]⟩,
  ⟨"dom_insert_before", [("id", .u32), ("child", .u32), ("next", .u32)], .unit,
    .method .element "insertBefore" ["element(child)", "element(next)"]⟩,
  ⟨"dom_first_child", [("id", .u32)], .u32,
    .expression "put(element(id).firstElementChild)"⟩,
  ⟨"dom_next_sibling", [("id", .u32)], .u32,
    .expression "put(element(id).nextElementSibling)"⟩,
  ⟨"dom_remove", [("id", .u32)], .unit,
    .method .element "remove" []⟩,
  ⟨"dom_attribute", [("id", .u32), ("name", .text), ("value", .text)], .unit,
    .method .element "setAttribute" ["name", "value"]⟩,
  ⟨"dom_id", [("id", .u32), ("value", .u32)], .unit,
    .method .element "setAttribute" [r#""data-id""#, "String(value)"]⟩,
  ⟨"dom_get_id", [("id", .u32)], .u32,
    .expression r#"Number(element(id).getAttribute("data-id"))"#⟩,
  ⟨"dom_hidden", [("id", .u32), ("value", .bool)], .unit,
    .write .htmlElement "hidden" "value"⟩,
  ⟨"dom_checked", [("id", .u32)], .bool,
    .read .input "checked"⟩,
  ⟨"dom_set_checked", [("id", .u32), ("value", .bool)], .unit,
    .write .input "checked" "value"⟩,
  ⟨"dom_value", [("id", .u32)], .text,
    .read .input "value"⟩,
  ⟨"dom_set_value", [("id", .u32), ("value", .text)], .unit,
    .write .input "value" "value"⟩,
  ⟨"dom_focus", [("id", .u32)], .unit,
    .method .htmlElement "focus" []⟩,
  ⟨"dom_key", [("id", .u32)], .text,
    .expression r#"eventProperty(id, KeyboardEvent.prototype, "key")"#⟩,
  ⟨"dom_prevent_default", [("id", .u32)], .unit,
    .expression "Event.prototype.preventDefault.call(frame?.values.get(id))"⟩,
  ⟨"dom_hash", [], .text,
    .expression "window.location.hash"⟩,
  ⟨"dom_text_eq", [("left", .text), ("right", .text)], .bool,
    .expression "left === right"⟩,
  ⟨"dom_listen", [("id", .u32), ("kind", .text), ("action", .u32)], .u32,
    .statements r#"  const { scope } = frame;
  const target = id === 0 ? window : element(id);
  const listener = scope.nextListener++;
  if (listener > 0xffffffff) throw new RangeError("DOM listener handle exhausted");
  const dispatch = event => scope.dispatch(action, event);
  target.addEventListener(kind, dispatch);
  scope.listeners.set(listener, () => target.removeEventListener(kind, dispatch));
  return listener;"#⟩,
  ⟨"dom_unlisten", [("id", .u32)], .unit,
    .statements r#"  const { listeners } = frame.scope;
  listeners.get(id)?.();
  listeners.delete(id);"#⟩,
  ⟨"dom_read_json", [("key", .text)], .optionalSnapshot,
    .statements r#"  try {
    const json = localStorage.getItem(key);
    return json === null ? null : { value: JSON.parse(json) };
  } catch {
    return null;
  }"#⟩,
  ⟨"dom_write_json", [("key", .text), ("value", .snapshot)], .unit,
    .statements r#"  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch {
    // Unavailable browser storage does not stop the application.
  }"#⟩
]

def snapshotContract := "{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"

def Shape.contract : Shape → String
  | .unit => "unit"
  | .u32 => "u32"
  | .bool => "bool"
  | .text => "text"
  | .snapshot => snapshotContract
  | .optionalSnapshot => "?" ++ snapshotContract

def Shape.guardName : Shape → String
  | .unit => "unit"
  | .u32 => "u32"
  | .bool => "bool"
  | .text => "text"
  | .snapshot => "snapshot"
  | .optionalSnapshot => "optionalSnapshot"

def Call.wrapper (call : Call) : String :=
  let guards := String.intercalate ", " (call.args.map Shape.guardName)
  s!"export const {call.name} = boundary(native.{call.name}, [{guards}], {call.result.guardName});\n"

def js := "// Generated from BrowserBoundary.lean.\n" ++
  "import * as native from './dom-platform.mjs';\n\n" ++
r#"function checked(value, valid, type) {
  if (!valid) throw new TypeError(`Invalid DOM boundary value: expected ${type}`);
  return value;
}
function boundary(call, params, result) {
  return (...args) => {
    checked(args.length, args.length === params.length, "arity");
    return result(call(...params.map((guard, i) => guard(args[i]))));
  };
}
function u32(value) {
  return checked(value, Number.isInteger(value) && value >= 0 && value <= 0xffffffff, "u32");
}
function bool(value) {
  return checked(value, typeof value === "boolean", "bool");
}
function text(value) {
  return checked(value, typeof value === "string" && value.isWellFormed(), "text");
}
function unit(value) {
  return checked(value, value === undefined, "unit");
}
function record(value, keys) {
  return checked(value, value !== null && typeof value === "object" && !Array.isArray(value)
    && keys.every(key => Object.hasOwn(value, key)), "record");
}
function snapshot(value) {
  record(value, ["version", "next_id", "tasks"]);
  u32(value.version);
  u32(value.next_id);
  checked(value.tasks, Array.isArray(value.tasks), "array");
  for (let i = 0; i < value.tasks.length; i++) {
    const task = value.tasks[i];
    record(task, ["id", "completed", "title"]);
    u32(task.id);
    bool(task.completed);
    text(task.title);
  }
  return value;
}
function optionalSnapshot(value) {
  if (value === null) return null;
  try {
    return { value: snapshot(record(value, ["value"]).value) };
  } catch (error) {
    if (error instanceof TypeError) return null;
    throw error;
  }
}

"# ++ String.intercalate "\n" (calls.map Call.wrapper)

def bindings : Lean.Json := Lean.Json.mkObj [
  ("owned_collections", Lean.toJson true),
  ("readable_locals", Lean.toJson true),
  ("export_only", Lean.toJson (["mount", "on_event", "unmount"] : List String)),
  ("imports", Lean.Json.mkObj (calls.map fun call =>
    (call.name, Lean.toJson (["./dom-checked.mjs", call.name] : List String)))),
  ("host_signatures", Lean.Json.mkObj (calls.map fun call =>
    (call.name, Lean.Json.arr #[Lean.toJson (call.args.map Shape.contract), Lean.toJson call.result.contract])))
]

def platform :=
  "// Generated from BrowserBoundary.lean and BrowserPlatform.lean.\n" ++
    BrowserPlatform.runtime ++ String.intercalate "\n" (calls.map Call.native) ++ "\n"

def entry :=
  "// Generated launcher for the browser Rust workspace.\n" ++
  "import { mount, on_event, unmount } from './todo-dom.mjs';\n" ++
  "import { start } from './dom-platform.mjs';\n" ++
  "export const stop = start(mount, on_event, unmount);\n"

end BrowserBoundary

def main : List String → IO UInt32
  | ["js"] => do IO.print BrowserBoundary.js; return 0
  | ["platform"] => do IO.print BrowserBoundary.platform; return 0
  | ["entry"] => do IO.print BrowserBoundary.entry; return 0
  | ["bindings"] => do IO.println BrowserBoundary.bindings.compress; return 0
  | _ => return 2
