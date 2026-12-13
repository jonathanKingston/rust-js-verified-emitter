import Std

/-! A model of regrouping closed public roots. The same local handler must
remain attached to its original external name. State includes any observable
writes, getter traces and exceptions. Neither the LLBC recognizer nor the
Oxc printer is formalized here. -/
namespace ClosedSections

variable {α σ ε : Type}

abbrev Handler (σ ε α : Type) := σ → Except ε α × σ
abbrev Section (σ ε α : Type) := String → Option (Handler σ ε α)

def linked (a b : Section σ ε α) (name : String) : Option (Handler σ ε α) :=
  match a name with
  | some f => some f
  | none => b name

theorem isolated (i start width j : Nat) (inside : i < width) :
    start + i ≠ start + width + j := by omega

theorem left (a b : Section σ ε α) (name : String) (f : Handler σ ε α)
    (found : a name = some f) :
    linked a b name = some f := by
  simp [linked, found]

theorem right (a b : Section σ ε α) (name : String) (f : Handler σ ε α)
    (fresh : a name = none) (found : b name = some f) :
    linked a b name = some f := by
  simp [linked, fresh, found]

theorem reorder (a b : Section σ ε α)
    (unique : ∀ n, a n = none ∨ b n = none) :
    linked a b = linked b a := by
  funext n
  rcases unique n with h | h
  · cases hb : b n <;> simp [linked, h, hb]
  · cases ha : a n <;> simp [linked, h, ha]

def invoke (f : Option (Handler σ ε α)) (s : σ) : Option (Except ε α × σ) :=
  f.map fun run => run s

theorem failed_state (a b : Section σ ε α) (name : String) (f : Handler σ ε α)
    (s t : σ) (e : ε) (fresh : a name = none) (found : b name = some f)
    (failure : f s = (.error e, t)) :
    invoke (linked a b name) s = some (.error e, t) := by
  rw [right a b name f fresh found]
  simp [invoke, failure]

-- A write through one authorized section followed by a read through
-- another. The intermediate state includes mutations and getter traces.
def callPair (table : Section σ ε α) (first second : String) (s : σ) :
    Option (Except ε α × σ) := do
  let write ← table first
  let read ← table second
  match write s with
  | (.error err, t) => return (.error err, t)
  | (.ok _, t) => return read t

theorem nested_state (a b : Section σ ε α) (i j : String) (f g : Handler σ ε α)
    (s t : σ) (x : α)
    (first : a i = some f) (fresh : a j = none) (second : b j = some g)
    (writes : f s = (.ok x, t)) :
    callPair (linked a b) i j s = some (g t) := by
  simp [callPair, left a b i f first, right a b j g fresh second, writes]

theorem stopped (a b : Section σ ε α) (i j : String) (f g : Handler σ ε α)
    (s t : σ) (e : ε)
    (first : a i = some f) (fresh : a j = none) (second : b j = some g)
    (failure : f s = (.error e, t)) :
    callPair (linked a b) i j s = some (.error e, t) := by
  simp [callPair, left a b i f first, right a b j g fresh second, failure]

#print axioms nested_state
#print axioms stopped
#print axioms isolated
#print axioms left
#print axioms right
#print axioms reorder
#print axioms failed_state
end ClosedSections
