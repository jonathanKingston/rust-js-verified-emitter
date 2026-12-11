import Std

/- Ordered reference model of pre-call state, host outcome and the success
   continuation. The actual Core interpreter and host ABI remain separate. -/
namespace CoreHostCall

def step (before : σ → σ) (call : σ → Except ε α × σ)
    (resume : α → σ → β × σ) (initial : σ) : Except ε β × σ :=
  let (response, committed) := call (before initial)
  match response with
  | .error error => (.error error, committed)
  | .ok value =>
    let (output, finalState) := resume value committed
    (.ok output, finalState)

theorem failure_keeps_ordered_state (before : σ → σ) (external : σ → σ)
    (resume : α → σ → β × σ) (state : σ) (error : ε) :
    step before (fun s => (.error error, external s)) resume state =
      (.error error, external (before state)) := rfl

theorem success_resumes_from_host_state {ε : Type u} (before : σ → σ) (external : σ → σ)
    (resume : α → σ → β × σ) (state : σ) (value : α) :
    step before (fun s => ((.ok value : Except ε α), external s)) resume state =
      let (output, finalState) := resume value (external (before state))
      (.ok output, finalState) := rfl

end CoreHostCall
#print axioms CoreHostCall.failure_keeps_ordered_state
#print axioms CoreHostCall.success_resumes_from_host_state
