namespace CoreExternalAppend

/- Scoped sequencing model. Raw values and host failures are abstract;
   this file does not interpret JavaScript arithmetic or property accesses. -/
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def bind (first : Effect σ ε α) (next : α → Effect σ ε β) : Effect σ ε β :=
  fun state =>
    match first state with
    | (.error error, current) => (.error error, current)
    | (.ok value, current) => next value current

def appendAndAdvance (append : Effect σ ε Unit) (observe : Effect σ ε α)
    (add : α → Effect σ ε α) (write : α → Effect σ ε Unit) : Effect σ ε Unit :=
  bind append fun _ =>
    bind observe fun raw =>
      bind (add raw) write

theorem append_error_skips_next_read (observe : Effect σ ε α)
    (add : α → Effect σ ε α) (write : α → Effect σ ε Unit)
    (before mutated : σ) (error : ε) :
    appendAndAdvance (fun _ => (.error error, mutated)) observe add write before =
      (.error error, mutated) := rfl

theorem add_error_keeps_committed_append
    (write : α → Effect σ ε Unit) (before committed : σ) (value : α) (error : ε) :
    appendAndAdvance (fun _ => (.ok (), committed)) (fun s => (.ok value, s))
      (fun _ s => (.error error, s)) write before = (.error error, committed) := rfl

theorem setter_receives_exact_arithmetic_result
    (write : α → Effect σ ε Unit) (before committed : σ) (observed result : α) :
    appendAndAdvance (fun _ => (.ok (), committed)) (fun s => (.ok observed, s))
      (fun _ s => (.ok result, s)) write before = write result committed := rfl

#print axioms append_error_skips_next_read
#print axioms add_error_keeps_committed_append
#print axioms setter_receives_exact_arithmetic_result

end CoreExternalAppend
