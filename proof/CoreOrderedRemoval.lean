/- The ordered removal model includes effects in the state even on failure.
   Capture can yield a different vector each time. A host can update any state
   or throw with an identity. The actual LLBC matcher, JS property access and
   the link between the two are checked separately by executable controls. -/
namespace CoreOrderedRemoval

inductive Failure where
  | bounds
  | panic
  | invalid
  | thrown (identity : Nat)
  deriving DecidableEq

inductive Outcome (σ α : Type) where
  | ok (value : α) (state : σ)
  | stop (reason : Failure) (state : σ)

structure Semantics (σ : Type) where
  capture : Nat → σ → Outcome σ Nat
  removeFirst : Nat → σ → Outcome σ Nat
  receiver : Nat → σ → Outcome σ Nat
  readHandle : Nat → σ → Outcome σ Nat
  invoke : Nat → String → Nat → σ → Outcome σ (Except String Unit)
  consume : Except String Unit → σ → Outcome σ Unit

structure Step where
  field : Nat
  receiver : Nat
  kind : String

variable {σ α β : Type} (sem : Semantics σ)

def source : List Step → σ → Outcome σ Unit
  | [], s => .ok () s
  | step :: rest, s =>
    match sem.capture step.field s with
    | .stop e state => .stop e state
    | .ok vector a =>
      match sem.removeFirst vector a with
      | .stop e state => .stop e state
      | .ok removed b =>
        match sem.receiver step.receiver b with
        | .stop e state => .stop e state
        | .ok target c =>
          match sem.readHandle removed c with
          | .stop e state => .stop e state
          | .ok handle d =>
            match sem.invoke target step.kind handle d with
            | .stop e state => .stop e state
            | .ok result f =>
              match sem.consume result f with
              | .stop e state => .stop e state
              | .ok _ next => source rest next

def bind (value : Outcome σ α) (next : α → σ → Outcome σ β) : Outcome σ β :=
  match value with
  | .ok x state => next x state
  | .stop e state => .stop e state

def lower (step : Step) (tail : σ → Outcome σ Unit) (s : σ) : Outcome σ Unit :=
  bind (sem.capture step.field s) fun vector a =>
  bind (sem.removeFirst vector a) fun removed b =>
  bind (sem.receiver step.receiver b) fun target c =>
  bind (sem.readHandle removed c) fun handle d =>
  bind (sem.invoke target step.kind handle d) fun result f =>
  bind (sem.consume result f) fun _ next => tail next

def run (steps : List Step) : σ → Outcome σ Unit :=
  steps.foldr (lower sem) (fun s => .ok () s)

theorem unroll_preserves_order (steps : List Step) (s : σ) :
    run sem steps s = source sem steps s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    change lower sem step (run sem rest) s = _
    rw [funext ih]
    rw [source]
    unfold lower
    cases sem.capture step.field s with
    | stop => rfl
    | ok vector a =>
      simp only [bind]
      cases sem.removeFirst vector a with
      | stop => rfl
      | ok row b =>
        simp only
        cases sem.receiver step.receiver b with
        | stop => rfl
        | ok target c =>
          simp only
          cases sem.readHandle row c with
          | stop => rfl
          | ok handle d =>
            simp only
            cases sem.invoke target step.kind handle d with
            | stop => rfl
            | ok result f =>
              simp only
              cases sem.consume result f <;> rfl

private theorem bind_failure {v : Outcome σ α} {f g : α → σ → Outcome σ β}
    {reason : Failure} {failed : σ}
    (next : ∀ x state, f x state = .stop reason failed → g x state = .stop reason failed)
    (h : bind v f = .stop reason failed) : bind v g = .stop reason failed := by
  cases v with
  | stop => exact h
  | ok x state => exact next x state h

theorem prefix_failure_stops (first rest : List Step) (s failed : σ) (e : Failure)
    (h : run sem first s = .stop e failed) :
    run sem (first ++ rest) s = .stop e failed := by
  induction first generalizing s with
  | nil => cases h
  | cons x xs ih =>
    change lower sem x (run sem xs) s = _ at h
    change lower sem x (run sem (xs ++ rest)) s = _
    unfold lower at h ⊢
    revert h
    repeat' (apply bind_failure; intro _ state)
    exact ih _

theorem late_throw_retains_removal (step : Step) (rest : List Step)
    (s a b failed : σ) (vector row exception : Nat)
    (cap : sem.capture step.field s = .ok vector a)
    (removed : sem.removeFirst vector a = .ok row b)
    (failure : sem.receiver step.receiver b = .stop (.thrown exception) failed) :
    run sem (step :: rest) s = .stop (.thrown exception) failed := by
  simp only [unroll_preserves_order, source, cap, removed, failure]

#print axioms unroll_preserves_order
#print axioms prefix_failure_stops
#print axioms late_throw_retains_removal
end CoreOrderedRemoval
