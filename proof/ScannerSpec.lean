import ScannerJs

/-!
What the scanner computes, independent of how a stream is split into chunks.

`markers` is a declarative count of `# ` heading markers at the start of an
LF-delimited line. `scanBytes_count` proves that the three-phase state machine
adds exactly that count, with the incoming phase standing for the bytes already
seen on the current line, and fails exactly when the total would exceed
`u32::MAX`. `scanBytes_append` makes chunking irrelevant. `runChunks_spec`
lifts this to the JavaScript module: feeding each returned state into the next
call gives the same result as one call on the concatenated input.
-/
namespace ScannerSpec
open JsLoops ScannerJs

/-- `# ` markers at line starts; `start` says whether the input begins a line. -/
def markers : Bool → List Nat → Nat
  | _, [] => 0
  | _, 10 :: rest => markers true rest
  | true, 35 :: 32 :: rest => 1 + markers false rest
  | _, _ :: rest => markers false rest

/-- The bytes of the current line that each phase summarizes: nothing (phase 0),
a line-start `#` (phase 1), or any other partial line (phase 2). -/
def context (p : Nat) : List Nat := if p = 0 then [] else if p = 1 then [35] else [0]

/-- The phase after one byte; the heading count never affects it. -/
def nextPhase (p b : Nat) : Nat :=
  if b = 10 then 0 else if b = 35 ∧ p = 0 then 1 else 2

def endPhase (p : Nat) (bs : List Nat) : Nat := bs.foldl nextPhase p

theorem markers_context_cons (p b : Nat) (bs : List Nat) :
    markers true (context p ++ b :: bs) =
      (if b = 32 ∧ p = 1 then 1 else 0) + markers true (context (nextPhase p b) ++ bs) := by
  unfold context nextPhase
  by_cases p0 : p = 0 <;> by_cases p1 : p = 1 <;>
    by_cases b10 : b = 10 <;> by_cases b35 : b = 35 <;> by_cases b32 : b = 32 <;>
    simp_all [markers] <;> (try omega) <;>
    (cases bs with
      | nil => simp [markers]
      | cons c cs => by_cases c32 : c = 32 <;> by_cases c10 : c = 10 <;> simp_all [markers])

theorem step_eq (p h b : Nat) :
    step p h b = if b = 32 ∧ p = 1 then (if h + 1 ≤ u32Max then some (2, h + 1) else none)
      else some (nextPhase p b, h) := by
  unfold step nextPhase
  by_cases b10 : b = 10 <;> by_cases b35 : b = 35 <;> by_cases b32 : b = 32 <;>
    by_cases p0 : p = 0 <;> simp_all

/-- The state machine adds the declarative marker count, or panics exactly when
that count would overflow the `u32` heading counter. -/
theorem scanBytes_count (bs : List Nat) (p h : Nat) (hh : h ≤ u32Max) :
    scanBytes bs p h =
      if h + markers true (context p ++ bs) ≤ u32Max then
        some (endPhase p bs, h + markers true (context p ++ bs))
      else none := by
  induction bs generalizing p h with
  | nil =>
    have : markers true (context p) = 0 := by
      unfold context; split <;> (try split) <;> simp [markers]
    simp [scanBytes, endPhase, this, hh]
  | cons b bs ih =>
    rw [markers_context_cons]
    simp only [scanBytes, step_eq, endPhase, List.foldl_cons]
    by_cases inc : b = 32 ∧ p = 1
    · obtain ⟨rfl, rfl⟩ := inc
      have np : nextPhase 1 32 = 2 := by simp [nextPhase]
      by_cases room : h + 1 ≤ u32Max
      · simp only [and_self, ite_true, room, np]
        rw [ih 2 (h + 1) room]
        simp only [endPhase, Nat.add_assoc]
      · simp only [and_self, ite_true, room, ite_false, np]
        have : ¬ (h + (1 + markers true (context 2 ++ bs)) ≤ u32Max) := by omega
        simp only [this, ite_false]
    · simp only [inc, ite_false, Nat.zero_add]
      rw [ih (nextPhase p b) h hh]
      rfl

/-! ## Chunking -/

theorem scanBytes_append (xs ys : List Nat) (p h : Nat) :
    scanBytes (xs ++ ys) p h = match scanBytes xs p h with
      | some (p, h) => scanBytes ys p h
      | none => none := by
  induction xs generalizing p h with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, scanBytes]
    cases step p h b with
    | none => rfl
    | some r => exact ih r.1 r.2

/-- Scan a stream chunk by chunk, feeding each returned state into the next call. -/
def scanChunks : List (List Nat) → Nat → Nat → Option (Nat × Nat)
  | [], p, h => some (p, h)
  | c :: cs, p, h => match scanBytes c p h with
    | some (p, h) => scanChunks cs p h
    | none => none

/-- Chunk boundaries do not matter, including a split between `#` and space. -/
theorem scanChunks_flatten (cs : List (List Nat)) (p h : Nat) :
    scanChunks cs p h = scanBytes cs.flatten p h := by
  induction cs generalizing p h with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanChunks, List.flatten_cons, scanBytes_append]
    cases scanBytes c p h with
    | none => rfl
    | some r => exact ih r.1 r.2

/-- Starting a stream at phase 0 with count `h`, any chunking counts exactly the
line-start `# ` markers of the whole stream. -/
theorem stream_count (cs : List (List Nat)) (h : Nat) (hh : h ≤ u32Max) :
    scanChunks cs 0 h =
      if h + markers true cs.flatten ≤ u32Max then
        some (endPhase 0 cs.flatten, h + markers true cs.flatten)
      else none := by
  rw [scanChunks_flatten, scanBytes_count _ _ _ hh]
  rfl

theorem endPhase_le (p : Nat) (bs : List Nat) : endPhase p bs ≤ max p 2 := by
  induction bs generalizing p with
  | nil => exact Nat.le_max_left _ _
  | cons b bs ih =>
    have := ih (nextPhase p b)
    have : nextPhase p b ≤ 2 := by unfold nextPhase; split <;> (try split) <;> omega
    simp only [endPhase, List.foldl_cons] at *
    omega

/-! ## The JavaScript module on a stream -/

/-- The phase and heading count of a returned `{ phase, headings }` record. -/
def stateOf : Value → Option (Nat × Nat)
  | .record [(_, .num p), (_, .num h)] => some (p, h)
  | _ => none

theorem stateOf_record (p h : Nat) :
    stateOf (.record [(phase, .num p), (headings, .num h)]) = some (p, h) := rfl

/-- Continue a stream with the state a call returned; stop on anything else. -/
def resume (r : Except Fault Value) (k : Nat → Nat → Except Fault Value) : Except Fault Value :=
  match r with
  | .ok v => match stateOf v with
    | some (p, h) => k p h
    | none => .ok v
  | .error e => .error e

/-- Call the module's `scan` export once per chunk, passing the returned phase
and heading count to the next call. Each call gets the linear fuel bound. -/
def runChunks (text : String) : List (List Nat) → Nat → Nat → Except Fault Value
  | [], p, h => .ok (.record [(phase, .num p), (headings, .num h)])
  | c :: cs, p, h =>
      resume (execute text (0 + 10 * c.length + 20) [.bytes c, .num p, .num h])
        (runChunks text cs)

theorem runChunks_of_calls (text : String)
    (calls : ∀ c p h, c.length ≤ u32Max → p ≤ u32Max → h ≤ u32Max →
      execute text (0 + 10 * c.length + 20) [.bytes c, .num p, .num h] =
        resultValue (scanBytes c p h))
    (cs : List (List Nat)) (p h : Nat) (small : ∀ c ∈ cs, c.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    runChunks text cs p h = resultValue (scanChunks cs p h) := by
  induction cs generalizing p h with
  | nil => simp only [runChunks, scanChunks, resultValue]
  | cons c cs ih =>
    have small_c := small c (by simp)
    rw [runChunks, scanChunks, calls c p h small_c hp hh]
    have count := scanBytes_count c p h hh
    cases hs : scanBytes c p h with
    | none => simp only [resultValue, resume]
    | some r =>
      obtain ⟨p', h'⟩ := r
      simp only [resultValue, resume, stateOf_record]
      rw [hs] at count
      split at count
      · simp only [Option.some.injEq, Prod.mk.injEq] at count
        obtain ⟨rfl, rfl⟩ := count
        have bound := endPhase_le p c
        exact ih _ _ (fun c' m => small c' (by simp [m])) (by unfold u32Max at *; omega)
          (by assumption)
      · cases count

/-- A module that parses to the reference AST, driven chunk by chunk, returns
the state machine's result on the whole stream. -/
theorem runChunks_spec (text : String) (parsed : parseModule text = some expected)
    (cs : List (List Nat)) (p h : Nat) (small : ∀ c ∈ cs, c.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    runChunks text cs p h = resultValue (scanBytes cs.flatten p h) := by
  rw [← scanChunks_flatten]
  exact runChunks_of_calls text
    (fun c p h small hp hh => certified_spec text parsed c p h 0 small hp hh) cs p h small hp hh

/-- From the initial state, the module counts exactly the line-start `# `
markers of the whole stream however it is chunked, and throws exactly when that
count exceeds `u32::MAX`. -/
theorem runChunks_count (text : String) (parsed : parseModule text = some expected)
    (cs : List (List Nat)) (small : ∀ c ∈ cs, c.length ≤ u32Max) :
    runChunks text cs 0 0 =
      if markers true cs.flatten ≤ u32Max then
        .ok (.record [(phase, .num (endPhase 0 cs.flatten)),
          (headings, .num (markers true cs.flatten))])
      else .error .thrown := by
  have zero : (0 : Nat) ≤ u32Max := Nat.zero_le _
  rw [runChunks_spec text parsed cs 0 0 small zero zero, scanBytes_count _ _ _ zero]
  simp only [context, ite_true, List.nil_append, Nat.zero_add]
  split <;> rfl

end ScannerSpec

#print axioms ScannerSpec.scanChunks_flatten
#print axioms ScannerSpec.runChunks_count
