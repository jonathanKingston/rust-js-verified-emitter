import Std

/-! Ordered effect schedules for public collection operations.
The input guard, getters, trim, and setters are parameters. An observer can
throw with an updated heap. Rows in the vector are identities and a snapshot
stores values. This file makes no parser or generated code assumptions. -/
namespace LlbcStandaloneCollections

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def thenStep (read : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match read s with
    | (.ok a, t) => next a t
    | (.error e, t) => (.error e, t)

def ret (a : α) : Step σ ε α := fun s => (.ok a, s)

-- The guard and the indexed access are two captures. Only the row returned
-- by the second capture is used for both the id and the write.
def visit (capture : Step σ ε vector) (guard : vector → Step σ ε Bool)
    (index : vector → Step σ ε row) (same : row → Step σ ε Bool)
    (write : row → Step σ ε Unit) (advance : Step σ ε Bool) : Step σ ε Bool :=
  thenStep capture fun first =>
  thenStep (guard first) fun more =>
    if more then
      thenStep capture fun second =>
      thenStep (index second) fun item =>
      thenStep (same item) fun hit =>
        if hit then thenStep (write item) fun _ => ret true else advance
    else ret false

theorem captured_write (capture : Step σ ε vector) (guard : vector → Step σ ε Bool)
    (index : vector → Step σ ε row) (same : row → Step σ ε Bool)
    (write : row → Step σ ε Unit) (advance : Step σ ε Bool)
    (s₀ s₁ s₂ s₃ s₄ s₅ : σ) (a b : vector) (r : row)
    (h₀ : capture s₀ = (.ok a, s₁)) (h₁ : guard a s₁ = (.ok true, s₂))
    (h₂ : capture s₂ = (.ok b, s₃)) (h₃ : index b s₃ = (.ok r, s₄))
    (h₄ : same r s₄ = (.ok true, s₅)) :
    visit capture guard index same write advance s₀ =
      thenStep (write r) (fun _ => ret true) s₅ := by
  simp [visit, thenStep, h₀, h₁, h₂, h₃, h₄]

theorem failed_second_capture (capture : Step σ ε vector) (guard : vector → Step σ ε Bool)
    (index : vector → Step σ ε row) (same : row → Step σ ε Bool)
    (write : row → Step σ ε Unit) (advance : Step σ ε Bool)
    (s₀ s₁ s₂ s₃ : σ) (a : vector) (e : ε)
    (h₀ : capture s₀ = (.ok a, s₁)) (h₁ : guard a s₁ = (.ok true, s₂))
    (h₂ : capture s₂ = (.error e, s₃)) :
    visit capture guard index same write advance s₀ = (.error e, s₃) := by
  simp [visit, thenStep, h₀, h₁, h₂]

def commit (write : Step σ ε Unit) (read : Step σ ε Nat)
    (increment : Nat → Step σ ε Nat) (publish : Nat → Step σ ε Unit) : Step σ ε Bool :=
  thenStep write fun _ => thenStep read fun n =>
  thenStep (increment n) fun value => thenStep (publish value) fun _ => ret true

theorem append_before_overflow (append : Step σ ε Unit) (read : Step σ ε Nat)
    (inc : Nat → Step σ ε Nat) (publish : Nat → Step σ ε Unit)
    (start pushed observed : σ) (e : ε)
    (h : append start = (.ok (), pushed))
    (r : read pushed = (.ok 4294967295, observed))
    (overflow : inc 4294967295 observed = (.error e, observed)) :
    commit append read inc publish start = (.error e, observed) := by
  simp [commit, thenStep, h, r, overflow]

-- Stable heaps use an explicit identity map. Two equal references always
-- observe the replacement. The earlier list of values stays independent.
abbrev Heap := Nat → String

def put (h : Heap) (i : Nat) (title : String) : Heap :=
  fun j => if i = j then title else h j

theorem alias_update (h : Heap) (i j : Nat) (title : String) (same : i = j) :
    put h i title j = title := by simp [put, same]

theorem other_rows (h : Heap) (i j : Nat) (title : String) (apart : i ≠ j) :
    put h i title j = h j := by simp [put, apart]

def freeze (h : Heap) (rows : List Nat) (staged : List String) : List String :=
  match rows with
  | [] => staged.reverse
  | r :: tail => freeze h tail (h r :: staged)

theorem ordered_copy (h : Heap) (rows : List Nat) (staged : List String) :
    freeze h rows staged = staged.reverse ++ rows.map h := by
  induction rows generalizing staged with
  | nil => simp [freeze]
  | cons r tail ih => simp [freeze, ih]

theorem retained_aliases (h : Heap) (i : Nat) (title : String) (tail : List Nat) :
    let before := freeze h (i :: i :: tail) []
    let after := put h i title
    (before, after i) = (h i :: h i :: tail.map h, title) := by
  simp [ordered_copy, put]

-- Arm lookup uses checked numeric discriminants. The proof does not depend
-- on their concrete values or the order of the source branches.
def runArms (code : Nat) : List (Nat × Step σ ε Bool) → Step σ ε Bool
  | [] => ret false
  | (tag, run) :: rest => if code == tag then run else runArms code rest

theorem first_match (code : Nat) (arms : List (Nat × Step σ ε Bool)) :
    runArms code arms =
      ((arms.find? (fun arm => code == arm.1)).map Prod.snd).getD (ret false) := by
  induction arms with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨tag, run⟩
    cases h : (code == tag) <;> simp [runArms, List.find?, h, ih]

-- Entry validation may itself observe the host. The wire view reuses the
-- checked identity without taking a second snapshot at the handoff.
def sharedRoot (guard : Step σ ε ρ) (run : ρ → Step σ ε α) : Step σ ε α :=
  thenStep guard fun receiver => thenStep (ret receiver) run

theorem shared_identity (guard : Step σ ε ρ) (run : ρ → Step σ ε α) :
    sharedRoot guard run = thenStep guard run := by
  funext s
  unfold sharedRoot thenStep
  rcases guard s with ⟨_ | r, t⟩ <;> rfl

-- State includes the trace of all getter effects. Only the detached prefix
-- is discarded on malformed input. Failure of a getter stays exceptional.
def stage (read : ι → Step σ ε (Option α)) :
    List ι → List α → Step σ ε (Option (List α))
  | [], acc => ret (some acc.reverse)
  | i :: rest, acc => thenStep (read i) fun value =>
    match value with
    | none => ret none
    | some a => stage read rest (a :: acc)

def collect (read : ι → Step σ ε (Option α)) : List ι → Step σ ε (Option (List α))
  | [] => ret (some [])
  | i :: rest => thenStep (read i) fun value =>
    match value with
    | none => ret none
    | some a => thenStep (collect read rest) fun tail => ret (tail.map (a :: ·))

theorem staged_reads (read : ι → Step σ ε (Option α)) (ids : List ι) (acc : List α) :
    stage read ids acc =
      thenStep (collect read ids) fun result => ret (result.map (acc.reverse ++ ·)) := by
  induction ids generalizing acc with
  | nil => funext s; simp [stage, collect, thenStep, ret]
  | cons i tail ih =>
    funext s
    simp only [stage, collect, thenStep]
    rcases h : read i s with ⟨_ | (_ | a), t⟩
    · rfl
    · rfl
    · simp only [ih, thenStep]
      rcases collect read tail t with ⟨_ | (_ | xs), u⟩ <;> simp [ret]

theorem invalid_discards_prefix (read : ι → Step σ ε (Option α))
    (i : ι) (rest : List ι) (acc : List α) (s t : σ)
    (bad : read i s = (.ok none, t)) :
    stage read (i :: rest) acc s = (.ok none, t) := by
  simp [stage, thenStep, bad, ret]

theorem failed_read_stops (read : ι → Step σ ε (Option α))
    (i : ι) (rest : List ι) (acc : List α) (s t : σ) (e : ε)
    (bad : read i s = (.error e, t)) :
    stage read (i :: rest) acc s = (.error e, t) := by
  simp [stage, thenStep, bad]

-- A private optional product is matched once before constructing the
-- owned public Option. This lemma assumes the already-checked decoder.
theorem publish_optional (decode : Step σ ε (Option α)) :
    (thenStep decode fun result => match result with
      | none => ret none
      | some a => ret (some a)) = decode := by
  funext s
  unfold thenStep
  rcases decode s with ⟨_ | (_ | a), t⟩ <;> rfl

#print axioms shared_identity
#print axioms staged_reads
#print axioms invalid_discards_prefix
#print axioms failed_read_stops
#print axioms publish_optional
#print axioms captured_write
#print axioms failed_second_capture
#print axioms append_before_overflow
#print axioms alias_update
#print axioms other_rows
#print axioms ordered_copy
#print axioms retained_aliases
#print axioms first_match
end LlbcStandaloneCollections
