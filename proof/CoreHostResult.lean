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

#print axioms host_throw_preserves_identity
#print axioms zero_query_handle_is_success
#print axioms ordinary_dom_error_enters_error_lane
#print axioms both_arms_refused
#print axioms malformed_error_refused
#print axioms missing_optional_text_is_success
#print axioms optional_text_is_success
end CoreHostResult
