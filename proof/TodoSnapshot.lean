-- Generated from schemas/todo_snapshot.json by tools/gen_todo_snapshot.py.
import BrowserWire

namespace BrowserBoundary

structure SavedTask where
  id : U32
  completed : Bool
  title : String

def decodeSavedTask : Wire → Option SavedTask
  | .object fields => do
      let id ← fields.lookup "id" >>= decodeU32
      let completed ← fields.lookup "completed" >>= decodeBool
      let title ← fields.lookup "title" >>= decodeText
      return { id, completed, title }
  | _ => none

structure Snapshot where
  version : U32
  nextId : U32
  tasks : List (SavedTask)

def decodeSnapshot : Wire → Option Snapshot
  | .object fields => do
      let version ← fields.lookup "version" >>= decodeU32
      let nextId ← fields.lookup "next_id" >>= decodeU32
      let tasks ← fields.lookup "tasks" >>= (decodeArray decodeSavedTask)
      return { version, nextId, tasks }
  | _ => none

def snapshotContract := "{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"

def snapshotGuard := r#"function snapshot(value) {
  record(value, ["version", "next_id", "tasks"]);
  u32(value.version);
  u32(value.next_id);
  checked(value.tasks, Array.isArray(value.tasks), "array");
  for (let i = 0; i < value.tasks.length; i++) {
    const item = value.tasks[i];
    record(item, ["id", "completed", "title"]);
    u32(item.id);
    bool(item.completed);
    text(item.title);
  }
  return value;
}
"#

end BrowserBoundary
