import Std

/-! Model of the checked optional text move and fresh vector append.
A host step carries the new world (including its effects) on both outcomes.
The private owner is inaccessible to the step. A step can perform several
scalar calls and can produce at most one append. The LLBC recognizer must
establish those hypotheses and effect-free deallocation. Linking the
recognizer and JS observation semantics to this model remains open. -/
namespace LlbcOptionalEffects

inductive Boxed (α : Type) where
  | absent
  | present (value : α)

def pack {α} : Option α → Boxed α
  | none => .absent
  | some x => .present x

def unpack {α} : Boxed α → Option α
  | .absent => none
  | .present x => some x

-- The inner object is opaque. No field access or copy is required.
theorem preserve_inner {α} (x : Option α) :
    (unpack (pack (some (pack x)))).map unpack = some x := by
  cases x <;> rfl

theorem distinct_absence {α} :
    pack (some (pack (none : Option α))) ≠ pack none := by
  intro h
  cases h

variable {World Fault Value : Type}

-- An accepted getter is evaluated once. Neither branch inspects its
-- returned string a second time, including when the getter throws.
def observe (r : World × Except Fault (Option Value)) : World × Except Fault Bool :=
  match r with
  | (w, .ok x) => (w, .ok x.isNone)
  | (w, .error e) => (w, .error e)

def observeBoxed (r : World × Except Fault (Option Value)) : World × Except Fault Bool :=
  match r with
  | (w, .ok x) => match pack x with
    | .absent => (w, .ok true)
    | .present _ => (w, .ok false)
  | (w, .error e) => (w, .error e)

theorem single_read (get : World → World × Except Fault (Option Value)) (w : World) :
    observeBoxed (get w) = observe (get w) := by
  generalize get w = r
  rcases r with ⟨_, e | (_ | _)⟩ <;> rfl

abbrev Step (W E A : Type) := W → W × Except E A
abbrev Output (W E A : Type) := W × Except E (List A)

-- Source evaluates the argument before activating the loan. Unwinding
-- releases the private owner and resumes the same exception.
def source (w : World) (xs : List Value) :
    List (Step World Fault Value) → Output World Fault Value
  | [] => (w, .ok xs)
  | step :: rest =>
    match step w with
    | (w', .error e) => (w', .error e)
    | (w', .ok a) => source w' (xs ++ [a]) rest

-- The checked append has a capacity trap. A reversed list models the
-- private builder, whose published value is in insertion order.
def lower (limit : Nat) (capacityFault : Fault) (w : World) (rev : List Value) :
    List (Step World Fault Value) → Output World Fault Value
  | [] => (w, .ok rev.reverse)
  | step :: rest =>
    match step w with
    | (w', .error e) => (w', .error e)
    | (w', .ok a) =>
      if rev.length < limit then lower limit capacityFault w' (a :: rev) rest
      else (w', .error capacityFault)

theorem resume (limit : Nat) (trap e : Fault) (w w' : World) (rev : List Value)
    (step : Step World Fault Value) (rest) (failed : step w = (w', .error e)) :
    lower limit trap w rev (step :: rest) = (w', .error e) := by
  simp [lower, failed]

theorem ordered (limit : Nat) (trap : Fault) (w : World) (xs : List Value)
    (steps : List (Step World Fault Value)) (bound : xs.length + steps.length ≤ limit) :
    lower limit trap w xs.reverse steps = source w xs steps := by
  induction steps generalizing w xs with
  | nil => simp [source, lower]
  | cons step rest ih =>
    simp only [List.length_cons] at bound
    have enough : xs.length < limit := by omega
    rcases h : step w with ⟨next, e | a⟩
    · simp [source, lower, h]
    · have nextBound : (xs ++ [a]).length + rest.length ≤ limit := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      simpa [source, lower, h, enough] using ih next (xs ++ [a]) nextBound

theorem fresh (limit : Nat) (trap : Fault) (w : World)
    (steps : List (Step World Fault Value)) (bound : steps.length ≤ limit) :
    lower limit trap w [] steps = source w [] steps := by
  exact ordered limit trap w [] steps (by simpa)

#print axioms preserve_inner
#print axioms distinct_absence
#print axioms single_read
#print axioms resume
#print axioms ordered
#print axioms fresh
end LlbcOptionalEffects
