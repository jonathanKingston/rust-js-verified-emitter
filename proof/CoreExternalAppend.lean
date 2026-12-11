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

/- The captured optional wrapper is observed once. JS's strict null
   comparison and the subsequent plain field access are modeled by supplied
   operations, including whatever failure or mutation the access observes. -/
def observeOptional (capture : Effect σ ε α) (isNull : α → Bool)
    (readPayload : α → Effect σ ε β) : Effect σ ε (Option β) :=
  bind capture fun observed =>
    if isNull observed then fun state => (.ok none, state)
    else bind (readPayload observed) fun value state => (.ok (some value), state)

theorem observed_null_skips_payload (capture : Effect σ ε α) (isNull : α → Bool)
    (readPayload : α → Effect σ ε β) (before captured : σ) (observed : α)
    (capturedOnce : capture before = (.ok observed, captured))
    (isNullValue : isNull observed = true) :
    observeOptional capture isNull readPayload before = (.ok none, captured) := by
  unfold observeOptional bind
  rw [capturedOnce]
  dsimp only
  rw [isNullValue]
  rfl

theorem payload_failure_keeps_selected_identity (capture : Effect σ ε α)
    (isNull : α → Bool) (readPayload : α → Effect σ ε β) (before captured failed : σ)
    (observed : α) (error : ε)
    (capturedOnce : capture before = (.ok observed, captured))
    (isObjectPath : isNull observed = false)
    (payloadFailed : readPayload observed captured = (.error error, failed)) :
    observeOptional capture isNull readPayload before = (.error error, failed) := by
  unfold observeOptional bind
  rw [capturedOnce]
  dsimp only
  rw [isObjectPath]
  change (match readPayload observed captured with
    | (.error failure, next) => (Except.error failure, next)
    | (.ok value, next) => (Except.ok (some value), next)) = (Except.error error, failed)
  rw [payloadFailed]

/- An outgoing checked consumer sees the exact observed values after the
   source-ordered field reads. This model abstracts native JS property reads
   and the consumer's shape check. -/
def stageRow (id : Effect σ ε α) (done : Effect σ ε β) (title : Effect σ ε γ)
    (publish : α → β → γ → Effect σ ε Unit) : Effect σ ε Unit :=
  bind id fun idValue =>
    bind done fun doneValue =>
      bind title fun titleValue => publish idValue doneValue titleValue

theorem failed_title_never_reaches_consumer (done : Effect σ ε β)
    (title : Effect σ ε γ) (publish : α → β → γ → Effect σ ε Unit)
    (before indexed observed failed : σ) (id : α) (completed : β) (error : ε)
    (doneRead : done indexed = (.ok completed, observed))
    (failure : title observed = (.error error, failed)) :
    stageRow (fun _ => (.ok id, indexed)) done title publish before =
      (.error error, failed) := by
  unfold stageRow bind
  dsimp only
  rw [doneRead]
  dsimp only
  rw [failure]

theorem consumer_receives_exact_observations
    (publish : α → β → γ → Effect σ ε Unit)
    (before indexed observed staged : σ) (id : α) (completed : β) (title : γ) :
    stageRow (fun _ => (.ok id, indexed)) (fun _ => (.ok completed, observed))
      (fun _ => (.ok title, staged)) publish before = publish id completed title staged := rfl

/- A nonmatching discriminant keeps the previous selection. Match outcomes
   and truthiness are supplied by the target, including late external data. -/
def latestSelection (previous : Bool) : Option Bool → Bool
  | none => previous
  | some current => current

theorem unknown_selector_keeps_previous (previous : Bool) :
    latestSelection previous none = previous := rfl

theorem matching_selector_replaces_previous (previous current : Bool) :
    latestSelection previous (some current) = current := rfl

/- The rendering phase samples the current model and editing field only
   after the distinct optional save has succeeded. Field reads and host
   transition behavior remain abstract. -/
def applyEffects (save : Option (Effect σ ε Unit)) (model : Effect σ ε α)
    (editing : Effect σ ε β) (render : α → β → Effect σ ε Unit) : Effect σ ε Unit :=
  let prepare := save.getD fun current => (.ok (), current)
  bind prepare fun _ =>
    bind model fun observedModel =>
      bind editing fun observedEditing => render observedModel observedEditing

theorem failed_save_skips_render (model : Effect σ ε α) (editing : Effect σ ε β)
    (render : α → β → Effect σ ε Unit) (before afterFailure : σ) (error : ε) :
    applyEffects (some fun _ => (.error error, afterFailure)) model editing render before =
      (.error error, afterFailure) := rfl

theorem successful_save_uses_fresh_model (model : Effect σ ε α) (editing : Effect σ ε β)
    (render : α → β → Effect σ ε Unit) (before afterSave : σ) :
    applyEffects (some fun _ => (.ok (), afterSave)) model editing render before =
      applyEffects none model editing render afterSave := rfl

#print axioms failed_save_skips_render
#print axioms successful_save_uses_fresh_model
#print axioms unknown_selector_keeps_previous
#print axioms matching_selector_replaces_previous
#print axioms failed_title_never_reaches_consumer
#print axioms consumer_receives_exact_observations
#print axioms observed_null_skips_payload
#print axioms payload_failure_keeps_selected_identity
#print axioms append_error_skips_next_read
#print axioms add_error_keeps_committed_append
#print axioms setter_receives_exact_arithmetic_result

end CoreExternalAppend
