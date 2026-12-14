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
-- For a borrowed sequence the binding is fixed but the receiver's
-- next method may have changed. A failing lookup or call retains its
-- state and ends the sequence, including effects of earlier calls.
def pushes (lookup : ρ → Step σ ε μ) (push : μ → ρ → β → Step σ ε α)
    (r : ρ) : List β → Step σ ε ρ
  | [] => fun s => (.ok r,s)
  | x :: xs => bind (lookup r) fun m => bind (push m r x) fun _ =>
      pushes lookup push r xs

theorem prefix_error (push : μ → ρ → β → Step σ ε α) (r : ρ) (xs ys : List β) (s t : σ) (e : ε)
    (stop : pushes lookup push r xs s = (.error e,t)) :
    pushes lookup push r (xs ++ ys) s = (.error e,t) := by
  induction xs generalizing s with
  | nil => simp [pushes] at stop
  | cons x xs ih =>
    simp only [List.cons_append, pushes, bind] at stop ⊢
    cases h : lookup r s with
    | mk result u =>
      cases result with
      | error err => simpa [h] using stop
      | ok m =>
        cases k : push m r x u with
        | mk res v =>
          cases res with
          | error err => simpa [h,k] using stop
          | ok a =>
            simp [h,k] at stop ⊢
            exact ih v stop

theorem ordinary_sequence (xs acc : List β) :
    pushes (ε:=Unit) (fun _ s => (.ok (),s))
      (fun _ _ v s => (.ok (),s ++ [v])) 7 xs acc = (.ok 7,acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [pushes]
  | cons x xs ih => simp [pushes,bind,ih,List.append_assoc]

theorem changed_method :
    pushes (ε:=Nat) (α:=Unit) (fun _ (s : Nat) => (.ok s,s))
        (fun m _ _ s => if m = 0 then (.ok (),s+1) else (.error m,s+1))
        7 ["a","b","c"] 0 = (.error 1,2) := by rfl

#print axioms prefix_error
#print axioms ordinary_sequence
#print axioms changed_method

-- A checked direct reborrow has no independent effects. The only
-- continuation retires the borrow and passes success or failure on.
def forward (guard : Step σ ε String) (leaf : String → Step σ ε ρ) :
    Step σ ε ρ :=
  bind guard fun x => bind (leaf x) fun r s => (.ok r,s)

theorem tail_return (guard : Step σ ε String) (leaf : String → Step σ ε ρ)
    (s : σ) : forward guard leaf s = bind guard leaf s := by
  cases h : guard s with
  | mk result t =>
    cases result with
    | error => simp [forward, bind, h]
    | ok x =>
      cases g : leaf x t with
      | mk answer u => cases answer <;> simp [forward, bind, h, g]

theorem forwarded_counter :
    forward (ε:=Unit) (fun (s : Nat) => (.ok "a",s+1))
      (fun _ s => (.ok s,s+1)) 1 = (.ok 2,3) := by rfl

#print axioms tail_return
#print axioms forwarded_counter

end FreshTextVector
