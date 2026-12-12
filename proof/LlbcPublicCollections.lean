import Std

namespace LlbcPublicCollections

/- Positive stable inputs are modeled as lists. The reversed prefix contains
   exactly the rows before the cursor. Removing a row consumes one input
   without extending that prefix, so its successor stays at the same cursor.
   This model does not assume that a JS getter is stable. Live effects below
   use a separate state and error model. -/

def walk (visit : α → Bool × Option α) : List α → Bool → List α → Bool × List α
  | [], changed, kept => (changed, kept.reverse)
  | row :: rest, changed, kept =>
    let (write, next) := visit row
    walk visit rest (changed || write) (match next with
      | none => kept
      | some item => item :: kept)

theorem ordered_rows (visit : α → Bool × Option α) (rows : List α)
    (changed : Bool) (kept : List α) :
    walk visit rows changed kept =
      (changed || rows.any (fun row => (visit row).1),
       kept.reverse ++ rows.filterMap (fun row => (visit row).2)) := by
  induction rows generalizing changed kept with
  | nil => simp [walk]
  | cons row rest ih =>
    rcases h : visit row with ⟨w, _ | item⟩ <;>
      simp [walk, h, ih, Bool.or_assoc]

def setFlag (wanted : Bool) (row : α × Bool) : Bool × Option (α × Bool) :=
  if row.2 == wanted then (false, some row) else (true, some (row.1, wanted))

theorem conditional_writes (rows : List (α × Bool)) (wanted : Bool) :
    walk (setFlag wanted) rows false [] =
      (rows.any (fun row => row.2 != wanted), rows.map (fun row => (row.1, wanted))) := by
  have step : setFlag (α := α) wanted =
      (fun row => (row.2 != wanted, some (row.1, wanted))) := by
    funext ⟨payload, flag⟩
    cases wanted <;> cases flag <;> rfl
  rw [ordered_rows, step]
  simp

def removeIf (predicate : α → Bool) (row : α) : Bool × Option α :=
  if predicate row then (true, none) else (false, some row)

theorem conditional_removals (rows : List α) (predicate : α → Bool) :
    walk (removeIf predicate) rows false [] =
      (rows.any predicate, rows.filter (fun row => !predicate row)) := by
  rw [ordered_rows]
  simp only [Bool.false_or, List.reverse_nil, List.nil_append]
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [Prod.mk.injEq] at ih
    cases h : predicate row <;>
      simp [removeIf, h] at ih ⊢ <;> simp [ih]

/- A public call observes the original record, validates any extra argument,
   then runs the ordered body on that same identity. A failure returns the
   state reached by the failing observer. This permits aliases and partial
   writes, including a setter that changes state before throwing. -/
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def bind (check : Effect σ ε α) (body : α → Effect σ ε β) : Effect σ ε β :=
  fun state => match check state with
    | (.ok input, next) => body input next
    | (.error e, next) => (.error e, next)

def entry (receiver : Effect σ ε ρ) (argument : Effect σ ε α)
    (body : ρ → α → Effect σ ε Bool) : Effect σ ε Bool :=
  bind receiver fun ref => bind argument (body ref)

theorem receiver_precedes_argument (argument : Effect σ ε α) (body : ρ → α → Effect σ ε Bool)
    (start failed : σ) (e : ε) :
    entry (fun _ => (.error e, failed)) argument body start = (.error e, failed) := rfl

theorem original_identity (body : ρ → α → Effect σ ε Bool) (ref : ρ) (arg : α)
    (start checked ready : σ) :
    entry (fun _ => (.ok ref, checked)) (fun _ => (.ok arg, ready)) body start =
      body ref arg ready := rfl

theorem late_failure_keeps_state (write : Effect σ ε Unit) (before after : σ) (e : ε)
    (commit : write before = (.ok (), after)) (rest : α → Effect σ ε Bool) :
    bind write (fun _ => bind (fun s => (.error e, s)) rest) before = (.error e, after) := by
  simp [bind, commit]

#print axioms ordered_rows
#print axioms conditional_writes
#print axioms conditional_removals
#print axioms receiver_precedes_argument
#print axioms original_identity
#print axioms late_failure_keeps_state

end LlbcPublicCollections
