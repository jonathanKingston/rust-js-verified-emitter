import Std

/- Normalized control flow for a conditional borrowed save followed by
   fresh projections. The store can include host state and a trace. Captures
   and calls can change it or throw. This assumes the checked operands,
   and leaves the callee bodies and LLBC and JS representation bridges open. -/
namespace LlbcDelegatedSave

variable {S M D E : Type}

abbrev Step (S E A : Type) := S → S × Except E A

structure Ops (S M D E : Type) where
  model : Step S E M
  editing : Step S E D
  save : M → Step S E Unit
  render : M → D → Step S E Unit

def andThen {A B : Type} (first : Step S E A) (next : A → Step S E B) : Step S E B :=
  fun s => match first s with
    | (t, .ok a) => next a t
    | (t, .error e) => (t, .error e)

def showFresh (ops : Ops S M D E) : Step S E Unit :=
  andThen ops.model fun m => andThen ops.editing fun d => ops.render m d

def source (ops : Ops S M D E) (flag : Bool) : Step S E Unit :=
  andThen (if flag then andThen ops.model ops.save else fun s => (s, .ok ()))
    fun _ => showFresh ops

def blocks (ops : Ops S M D E) (flag : Bool) (s : S) : S × Except E Unit :=
  if flag then
    match ops.model s with
    | (t, .error e) => (t, .error e)
    | (t, .ok m) =>
      match ops.save m t with
      | (u, .error e) => (u, .error e)
      | (u, .ok _) => showFresh ops u
  else showFresh ops s

theorem same_schedule (ops : Ops S M D E) (flag : Bool) (s : S) :
    source ops flag s = blocks ops flag s := by
  cases flag
  · rfl
  · simp only [source, blocks, andThen, ite_true]
    cases h : ops.model s with
    | mk t e =>
      cases e with
      | error => rfl
      | ok m => cases h' : ops.save m t with
        | mk u r => cases r <;> simp [h']

theorem save_failure (ops : Ops S M D E) {s t u : S} {m : M} {e : E}
    (read : ops.model s = (t, .ok m)) (fail : ops.save m t = (u, .error e)) :
    blocks ops true s = (u, .error e) := by simp [blocks, read, fail]

theorem fresh_after_save (ops : Ops S M D E) {s t u : S} {m : M}
    (read : ops.model s = (t, .ok m)) (done : ops.save m t = (u, .ok ())) :
    blocks ops true s = showFresh ops u := by simp [blocks, read, done]

end LlbcDelegatedSave
