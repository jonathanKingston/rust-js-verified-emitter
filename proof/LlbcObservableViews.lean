import Std

/-! A state contains the caller's heap and any observable trace. A failing
getter may change both. Validation is a total, effect-free predicate on an
already captured value. There is no assumption of stable live getters. -/
namespace LlbcObservableViews

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def seqStep (read : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match read s with
  | (.ok v, t) => next v t
  | (.error e, t) => (.error e, t)

def checked (read : Step σ ε α) (valid : α → Bool) (invalid : ε) : Step σ ε α :=
  seqStep read fun v t =>
    if valid v then (.ok v, t) else (.error invalid, t)

-- The continuation can observe aliases or reenter. It starts from the
-- actual post-read state. An accessor exception retains its own token.
theorem live_observation (read : Step σ ε α) (valid : α → Bool) (invalid : ε)
    (next : α → Step σ ε β) (s : σ)
    (admitted : ∀ v t, read s = (.ok v, t) → valid v = true) :
    seqStep (checked read valid invalid) next s = seqStep read next s := by
  cases h : read s with
  | mk result t =>
    cases result with
    | ok v => simp [seqStep, checked, h, admitted v t h]
    | error _ => simp [seqStep, checked, h]

-- An earlier effect can publish a row. Validate the new observation before
-- any use (e.g. arithmetic or writing the counter), retaining the new heap.
theorem refused_after_write (publish : Step σ ε Unit) (read : Step σ ε α)
    (valid : α → Bool) (invalid : ε) (useValue : α → Step σ ε β)
    (s t u : σ) (v : α) (written : publish s = (.ok (), t))
    (later : read t = (.ok v, u)) (bad : valid v = false) :
    seqStep publish (fun _ => seqStep (checked read valid invalid) useValue) s =
      (.error invalid, u) := by
  simp [seqStep, checked, written, later, bad]

-- In a projection, the next observation happens before detachment. A
-- wire consumer requires a typed operand before going to the next row.
def staged (read : Step σ ε α) (later : Step σ ε Unit)
    (valid : α → Bool) (invalid : ε) : Step σ ε Unit :=
  seqStep read fun v => seqStep later fun _ t =>
    if valid v then (.ok (), t) else (.error invalid, t)

theorem validation_order (read : Step σ ε α) (later : Step σ ε Unit)
    (valid : α → Bool) (invalid token : ε) (s t u : σ) (v : α)
    (observed : read s = (.ok v, t)) (bad : valid v = false)
    (raised : later t = (.error token, u)) :
    staged read later valid invalid s = (.error token, u) ∧
    seqStep (checked read valid invalid) (fun _ => later) s = (.error invalid, t) := by
  simp [staged, checked, seqStep, observed, bad, raised]

-- A nonthrowing finally action can itself change the observable heap.
def cleanup (body : Step σ ε α) (leave : σ → σ) : Step σ ε α :=
  fun s => let (out, t) := body s; (out, leave t)

theorem reentrant_failure (write : Step σ ε Unit) (nested : Step σ ε α)
    (leave : σ → σ) (resumeOuter : α → Step σ ε β)
    (s t u : σ) (token : ε) (written : write s = (.ok (), t))
    (raised : nested t = (.error token, u)) :
    seqStep write (fun _ => seqStep (cleanup nested leave) resumeOuter) s =
      (.error token, leave u) := by
  simp [seqStep, cleanup, written, raised]

-- Project just the Circle payload field. Other observations (including the
-- tag and key enumeration) are held fixed and silent in this comparison.
def once (read : Step σ ε Nat) (compute : Nat → Step σ ε α) := seqStep read compute

def repeated (read : Step σ ε Nat) (compute : Nat → Step σ ε α) :=
  seqStep read fun _ => seqStep read fun _ => seqStep read fun _ => seqStep read compute

theorem silent_stable (read : Step σ ε Nat) (compute : Nat → Step σ ε α)
    (s : σ) (n : Nat) (stable : read s = (.ok n, s)) :
    repeated read compute s = once read compute s := by
  simp [repeated, once, seqStep, stable]

def changing : Step Nat Unit Nat := fun n => (.ok (n+1), n+1)
def twice : Nat → Step Nat Unit Nat := fun n s => (.ok (2*n), s)

theorem changing_witness :
    repeated changing twice 0 = (.ok 8, 4) ∧ once changing twice 0 = (.ok 2, 1) :=
  ⟨rfl, rfl⟩

def failsLater : Step Nat Unit Nat
  | 0 => (.ok 7, 1)
  | n+1 => (.error (), n+2)

theorem late_failure_witness :
    repeated failsLater twice 0 = (.error (), 2) ∧ once failsLater twice 0 = (.ok 14, 1) :=
  ⟨rfl, rfl⟩

#print axioms live_observation
#print axioms refused_after_write
#print axioms validation_order
#print axioms reentrant_failure
#print axioms silent_stable
#print axioms changing_witness
#print axioms late_failure_witness

end LlbcObservableViews
