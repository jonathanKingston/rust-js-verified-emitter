import Std

/-! A scoped step model for a checked string and a fresh vector.
The host chooses a method and can change the receiver or throw at
either observation. The model makes no assumptions about JS lookup. -/
namespace FreshTextVector

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def bind (f : Step σ ε α) (k : α → Step σ ε β) : Step σ ε β :=
  fun s => match f s with
    | (.error e, t) => (.error e, t)
    | (.ok a, t) => k a t

-- The method returns a separate value, which Rust ignores.
def emit (validate : Step σ ε String) (fresh : Step σ ε ρ)
    (lookup : ρ → Step σ ε μ) (push : μ → ρ → String → Step σ ε α) : Step σ ε ρ :=
  bind validate fun x => bind fresh fun r =>
    bind (lookup r) fun method => bind (push method r x) fun _ t => (.ok r, t)

variable (validate : Step σ ε String) (fresh : Step σ ε ρ)
    (lookup : ρ → Step σ ε μ) (push : μ → ρ → String → Step σ ε α)

theorem invalid (s t : σ) (e : ε) (stop : validate s = (.error e, t)) :
    emit validate fresh lookup push s = (.error e, t) := by
  simp [emit, bind, stop]

theorem lookup_throw (s t u v : σ) (x : String) (r : ρ) (e : ε)
    (a : validate s = (.ok x, t)) (b : fresh t = (.ok r, u))
    (c : lookup r u = (.error e, v)) :
    emit validate fresh lookup push s = (.error e, v) := by
  simp [emit, bind, a, b, c]

theorem receiver (s t u v w : σ) (x : String) (r : ρ) (m : μ) (res : Except ε α)
    (a : validate s = (.ok x, t)) (b : fresh t = (.ok r, u))
    (c : lookup r u = (.ok m, v)) (d : push m r x v = (res, w)) :
    emit validate fresh lookup push s = (res.map (fun _ => r), w) := by
  cases res <;> simp [emit, bind, a, b, c, d, Except.map]

-- Ordinary push on the empty receiver has the owned Core value.
def ordinary (x : String) : Step (List String) Unit Nat :=
  emit (fun s => (.ok x, s)) (fun _ => (.ok 7, []))
    (fun _ s => (.ok (), s)) (fun _ _ v s => (.ok 1, s ++ [v]))

theorem ordinary_agrees (x : String) (s : List String) :
    ordinary x s = (.ok 7, [x]) := by rfl

theorem changed_before_throw :
    emit (ε := Nat) (α := Unit) (fun s : Nat => (.ok "", s))
      (fun s => (.ok 7, s)) (fun _ s => (.ok (), s+1))
      (fun _ _ _ s => (.error 19, s+1)) 0 = (.error 19, 2) := by rfl

-- A parameterless producer only allocates. The counter models a
-- fresh receiver identity independent of any prototype observation.
def alloc : Step Nat Unit Nat := fun s => (.ok s, s+1)

theorem independent (s : Nat) :
    bind alloc (fun a => bind alloc (fun b t => (.ok (a,b), t))) s =
      (.ok (s,s+1), s+2) := by rfl

theorem advances_freshness : bind alloc (fun _ => alloc) 7 = (.ok 8, 9) := by rfl

-- Moving an already validated string and copying a borrowed str have
-- identical contents at the push. No second validation or host call.
theorem move_agrees (s : σ) (x : String) :
    emit (fun t => (.ok x,t)) fresh lookup push s =
      bind fresh (fun r => bind (lookup r) (fun m =>
        bind (push m r x) (fun _ t => (.ok r,t)))) s := by rfl

#print axioms independent
#print axioms advances_freshness
#print axioms move_agrees
#print axioms invalid
#print axioms lookup_throw
#print axioms receiver
#print axioms ordinary_agrees
#print axioms changed_before_throw
end FreshTextVector
