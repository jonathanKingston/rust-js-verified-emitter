import Std

namespace LlbcHostedEnumSetter

def update (state : Frame × Enum) (selected : Except Error Enum) :
    Except Error (Frame × Enum) :=
  match selected with
  | .error failure => .error failure
  | .ok value => .ok (state.1, value)

theorem selection_failure_prevents_write (state : Frame × Enum) (failure : Error) :
    update state (.error failure) = (Except.error failure : Except Error (Frame × Enum)) :=
  rfl

theorem successful_write_preserves_other_fields (state : Frame × Enum) (value : Enum) :
    update (Error := Error) state (.ok value) = .ok (state.1, value) :=
  rfl

end LlbcHostedEnumSetter

#print axioms LlbcHostedEnumSetter.selection_failure_prevents_write
#print axioms LlbcHostedEnumSetter.successful_write_preserves_other_fields
