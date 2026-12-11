import Std

/- Model the destructor's payload effect and the original propagated error.
   The source pass must establish the None tag and exact generated glue. -/
namespace CoreKnownEmptyOption

def destroy (drop : α → σ → σ) (value : Option α) (state : σ) : σ :=
  match value with
  | none => state
  | some payload => drop payload state

def duringUnwind (drop : α → σ → σ) (value : Option α)
    (state : σ) (error : ε) : Except ε Unit × σ :=
  (.error error, destroy drop value state)

theorem empty_preserves_state (drop : α → σ → σ) (state : σ) :
    destroy drop none state = state := rfl

theorem empty_preserves_original_error (drop : α → σ → σ) (state : σ) (error : ε) :
    duringUnwind drop none state error = (.error error, state) := rfl

theorem some_can_run_destructor (drop : α → σ → σ) (payload : α) (state : σ) :
    destroy drop (some payload) state = drop payload state := rfl

end CoreKnownEmptyOption
#print axioms CoreKnownEmptyOption.empty_preserves_state
#print axioms CoreKnownEmptyOption.empty_preserves_original_error
#print axioms CoreKnownEmptyOption.some_can_run_destructor
