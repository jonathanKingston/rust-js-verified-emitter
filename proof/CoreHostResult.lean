import BrowserBoundary

/- The checked wire result feeds exactly one of two typed private lanes. This
   is the wire/value model. Browser tests separately exercise native JS traps,
   own-key enumeration, and the AST-built decoder. -/
namespace CoreHostResult
open BrowserBoundary

inductive Observation where
  | returned (wire : Wire)
  | threw (exception : Nat)

inductive Lane (α : Type) where
  | ok (value : α)
  | err (name : String)
  | refused
  | threw (exception : Nat)

def enter (shape : Shape) : Observation → Lane shape.RustValue
  | .threw exception => .threw exception
  | .returned wire =>
    match decode (.result shape) wire with
    | some (.ok value) => .ok value
    | some (.error error) => .err error.name
    | none => .refused

theorem host_throw_preserves_identity (shape : Shape) (exception : Nat) :
    enter shape (.threw exception) = .threw exception := rfl

theorem zero_query_handle_is_success :
    enter .u32 (.returned (.object [("ok", .nat 0)])) = .ok ⟨0, by decide⟩ := rfl

theorem ordinary_dom_error_enters_error_lane (shape : Shape) (name : String) :
    enter shape (.returned (.object [("err", .object [("name", .text name)])])) = .err name := rfl

theorem both_arms_refused (shape : Shape) (ok error : Wire) :
    enter shape (.returned (.object [("ok", ok), ("err", error)])) = .refused := rfl

theorem malformed_error_refused (shape : Shape) :
    enter shape (.returned (.object [("err", .object [("name", .nat 0)])])) = .refused := rfl

theorem missing_optional_text_is_success :
    enter .optionalText (.returned (.object [("ok", .null)])) = .ok none := rfl

theorem optional_text_is_success (value : String) :
    enter .optionalText (.returned (.object [("ok", .object [("value", .text value)])])) =
      .ok (some value) := rfl

/- Observable drop effects in the admitted model. Allocation bookkeeping is
   outside this observation. The LLBC checker separately checks the standard
   glue and both payloads, including each generated nominal field drop. -/
inductive DropEffect where
  | quiet
  | threw (exception : Nat)
  deriving DecidableEq

def dropResult (ok err : DropEffect) : Option (Except Unit Unit) → DropEffect
  | none => .quiet
  | some (.ok _) => ok
  | some (.error _) => err

theorem checked_result_drop_is_quiet (slot : Option (Except Unit Unit)) :
    dropResult .quiet .quiet slot = .quiet := by
  cases slot with
  | none => rfl
  | some result => cases result <;> rfl

def resume : List DropEffect → Nat → Option Nat
  | [], exception => some exception
  | .quiet :: remaining, exception => resume remaining exception
  | .threw _ :: _, _ => none

theorem checked_cleanup_resumes_original (effects : List DropEffect) (exception : Nat)
    (checked : ∀ effect ∈ effects, effect = .quiet) :
    resume effects exception = some exception := by
  induction effects with
  | nil => rfl
  | cons effect remaining ih =>
    rw [checked effect (by simp)]
    exact ih (fun next member => checked next (by simp [member]))

theorem throwing_cleanup_cannot_be_erased (original cleanup : Nat) :
    resume [.threw cleanup] original ≠ some original := by simp [resume]

/- A caller decides how to handle absence or a checked DOM Err. A thrown
   host exception propagates before that caller's policy is applied. -/
inductive LookupOutcome where
  | returned (handle : Nat)
  | panic
  | refused
  | threw (exception : Nat)

def lookup (required : Bool) (observation : Observation) : LookupOutcome :=
  let absent := if required then .panic else .returned 0
  match enter .u32 observation with
  | .ok handle => if handle.val = 0 then absent else .returned handle.val
  | .err _ => absent
  | .refused => .refused
  | .threw exception => .threw exception

theorem missing_handle_policy (required : Bool) :
    lookup required (.returned (.object [("ok", .nat 0)])) =
      (if required then .panic else .returned 0) := rfl

theorem checked_dom_error_policy (required : Bool) (name : String) :
    lookup required (.returned (.object [("err", .object [("name", .text name)])])) =
      (if required then .panic else .returned 0) := rfl

theorem lookup_keeps_exception_identity (required : Bool) (exception : Nat) :
    lookup required (.threw exception) = .threw exception := rfl

#print axioms missing_handle_policy
#print axioms checked_dom_error_policy
#print axioms lookup_keeps_exception_identity

#print axioms checked_result_drop_is_quiet
#print axioms checked_cleanup_resumes_original
#print axioms throwing_cleanup_cannot_be_erased

#print axioms host_throw_preserves_identity
#print axioms zero_query_handle_is_success
#print axioms ordinary_dom_error_enters_error_lane
#print axioms both_arms_refused
#print axioms malformed_error_refused
#print axioms missing_optional_text_is_success
#print axioms optional_text_is_success
end CoreHostResult
