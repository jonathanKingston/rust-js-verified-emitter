import CoreCalls

/- General block-transition models for cyclic Core control and a local dispatch
loop. These are not a proof of the Rust validator, Oxc printer, native JavaScript
or source-to-Core loop lowering. Fuel here counts blocks, unlike the executable
interpreter's instruction/terminator budget. No termination claim is made. -/
namespace CoreControl
open CoreScalar (Trap)
inductive Step (State Value : Type) where
  | jump : State → Step State Value
  | done : Value → Step State Value
  | fail : Trap → Step State Value

def run (next : State → Step State Value) : Nat → State → Option (Except Trap Value)
  | 0, _ => none
  | fuel + 1, state => match next state with
    | .jump target => run next fuel target
    | .done value => some (.ok value)
    | .fail error => some (.error error)

inductive Terminates (next : State → Step State Value) : State → Except Trap Value → Prop where
  | done (h : next state = .done value) : Terminates next state (.ok value)
  | fail (h : next state = .fail error) : Terminates next state (.error error)
  | jump (h : next state = .jump target) :
      Terminates next target result → Terminates next state result

theorem bounded_run_is_sound (next : State → Step State Value) (fuel : Nat)
    (state : State) (result : Except Trap Value) (h : run next fuel state = some result) :
    Terminates next state result := by
  induction fuel generalizing state with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases step : next state with
    | done value =>
      simp [run, step] at h
      subst result
      exact .done step
    | fail error =>
      simp [run, step] at h
      subst result
      exact .fail step
    | jump target =>
      exact .jump step (ih target (by simpa [run, step] using h))

theorem every_terminating_trace_has_fuel (trace : Terminates next state result) :
    ∃ fuel, run next fuel state = some result := by
  induction trace with
  | done h => exact ⟨1, by simp [run, h]⟩
  | fail h => exact ⟨1, by simp [run, h]⟩
  | jump h _ ih =>
    obtain ⟨fuel, enough⟩ := ih
    exact ⟨fuel + 1, by simp [run, h, enough]⟩

/- Typed edge operands are read from the saved environment. Rebinding the
incoming slots cannot affect another operand in the same transfer. -/
def transfer (saved : Nat → Value) (operands : List Nat) : List Value :=
  operands.map saved

theorem parallel_swap (saved : Nat → Value) (a b : Nat) :
    transfer saved [b, a] = [saved b, saved a] := rfl

theorem transfer_preserves_captured_value (saved : Nat → Value) (a b capture : Nat) :
    transfer saved [b, a, capture] = [saved b, saved a, saved capture] := rfl

/- Inlining one forward edge. A materialized parameter array and the
corresponding immutable caller symbols give the same environment to *any*
continuation, including one observing alias identity or returning a trap.
Only already-evaluated operands are substituted. -/
theorem forward_aliases {α β : Type} (saved : Nat → α) (args : List Nat)
    (body : (Fin args.length → α) → β) :
    body (fun i => (transfer saved args)[i.val]'(by simp [transfer])) =
    body (fun i => saved (args.get i)) := by
  congr 1
  funext i
  simp [transfer, List.get_eq_getElem]

#print axioms forward_aliases

/- Compact dispatch. Number parameter slots from zero. Immutable instruction
results and a successfully evaluated leading payload can be represented by
fresh source indices beyond the destination prefix. The proof starts after
these observations and does not justify reordering or dropping them. -/
namespace Slots

variable {α : Type}

def move (saved live : Nat → α) (capture : Nat → Bool) (dst src i : Nat) : α :=
  if src = dst then live i
  else if i = dst then (if capture src then saved src else live src) else live i

def execute (saved : Nat → α) (capture : Nat → Bool) :
    List Nat → Nat → (Nat → α) → (Nat → α)
  | [], _, live => live
  | src :: rest, dst, live =>
    execute saved capture rest (dst + 1) (move saved live capture dst src)

def readSlots (live : Nat → α) (start : Nat) : Nat → List α
  | 0 => []
  | n + 1 => live start :: readSlots live (start + 1) n

private theorem earlier (saved live : Nat → α) (capture : Nat → Bool)
    (args : List Nat) (dst i : Nat) (h : i < dst) :
    execute saved capture args dst live i = live i := by
  induction args generalizing live dst with
  | nil => rfl
  | cons src rest ih =>
    rw [execute, ih _ _ (by omega)]
    simp [move, Nat.ne_of_lt h]

private theorem simulate (saved live : Nat → α) (capture : Nat → Bool)
    (args : List Nat) (dst : Nat)
    (untouched : ∀ i, dst ≤ i → live i = saved i)
    (safe : ∀ j src, args[j]? = some src → src < dst + j → capture src = true) :
    readSlots (execute saved capture args dst live) dst args.length = transfer saved args := by
  induction args generalizing live dst with
  | nil => rfl
  | cons src rest ih =>
    rw [execute, List.length_cons, readSlots, earlier _ _ _ _ _ _ (by omega)]
    have head : move saved live capture dst src dst = saved src := by
      by_cases same : src = dst
      · simp [move, same, untouched dst (by omega)]
      by_cases prior : src < dst
      · simp [move, same, safe 0 src (by simp) (by omega)]
      · simp [move, same, untouched src (by omega)]
    rw [head, ih]
    · rfl
    · intro i hi
      simp [move, show i ≠ dst by omega, untouched i (by omega)]
    · intro j k hj hk
      exact safe (j + 1) k (by simpa using hj) (by omega)

/- The emitter may capture additional slots for the other branch or for
checked array operands. Only a use strictly to the right requires a snapshot.
This includes swaps, longer cycles, fan-out and changing edge arities. -/
theorem parallel_copy (saved : Nat → α) (args : List Nat) (capture : Nat → Bool)
    (covers : ∀ i, i ∈ args.drop (i + 1) → capture i = true) :
    readSlots (execute saved capture args 0 saved) 0 args.length = transfer saved args := by
  apply simulate _ _ _ _ _ (fun _ _ => rfl)
  intro j src hj h
  apply covers
  apply List.mem_of_getElem? (i := j - (src + 1))
  rw [List.getElem?_drop, show src + 1 + (j - (src + 1)) = j by omega]
  exact hj

#print axioms parallel_copy
end Slots

/- A dispatch loop changing only representation preserves every bounded result,
provided each actual transition has been shown to commute with decoding. The
Rust/Oxc transformation must still establish this hypothesis. -/
def mapStep (decode : Concrete → Abstract) : Step Concrete Value → Step Abstract Value
  | .jump target => .jump (decode target)
  | .done value => .done value
  | .fail error => .fail error

theorem dispatch_simulation (abstract : Abstract → Step Abstract Value)
    (concrete : Concrete → Step Concrete Value) (decode : Concrete → Abstract)
    (commutes : ∀ state, mapStep decode (concrete state) = abstract (decode state))
    (fuel : Nat) (state : Concrete) :
    run concrete fuel state = run abstract fuel (decode state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    have h := commutes state
    cases step : concrete state with
    | jump target =>
      simp only [step, mapStep] at h
      simp [run, step, ← h, ih]
    | done value =>
      simp only [step, mapStep] at h
      simp [run, step, ← h]
    | fail error =>
      simp only [step, mapStep] at h
      simp [run, step, ← h]

#print axioms bounded_run_is_sound
#print axioms every_terminating_trace_has_fuel
#print axioms parallel_swap
#print axioms transfer_preserves_captured_value
#print axioms dispatch_simulation
/- One bounded region expands ordinary jumps until the next loop header,
return or trap. Each expanded jump consumes one unit of static depth. At
depth zero the residual jump is left intact. Header equality and the bound
come from the planner in the implementation. State may carry a trace. -/
def region (next : State → Step State Value) (header : State → Bool) :
    Nat → State → Step State Value
  | 0, s => next s
  | d + 1, s => match next s with
    | .jump t => if header t then .jump t else region next header d t
    | .done v => .done v
    | .fail e => .fail e

/- A region step is one or more original steps. The weight counts consumed
source blocks and is strictly positive, even for an immediate back edge. -/
private theorem region_weight (next : State → Step State Value) (header : State → Bool)
    (depth : Nat) (s : State) :
    ∃ extra : Nat, ∀ fuel, run next (fuel + extra + 1) s =
      match region next header depth s with
      | .jump t => run next fuel t
      | .done v => some (.ok v)
      | .fail e => some (.error e) := by
  induction depth generalizing s with
  | zero => exact ⟨0, fun _ => rfl⟩
  | succ d ih =>
    cases h : next s with
    | done v => exact ⟨0, fun _ => by simp [run, region, h]⟩
    | fail e => exact ⟨0, fun _ => by simp [run, region, h]⟩
    | jump t =>
      cases hh : header t with
      | true => exact ⟨0, fun _ => by simp [run, region, h, hh]⟩
      | false =>
        obtain ⟨extra, weight⟩ := ih t
        refine ⟨extra + 1, fun fuel => ?_⟩
        rw [run, h, region, h]
        simpa [hh, Nat.add_assoc] using weight fuel

theorem region_terminates_iff (next : State → Step State Value) (header : State → Bool)
    (depth : Nat) (s : State) (result : Except Trap Value) :
    Terminates (region next header depth) s result ↔ Terminates next s result := by
  constructor
  · intro trace
    induction trace with
    | @done s v h =>
      obtain ⟨n, weight⟩ := region_weight next header depth s
      exact bounded_run_is_sound next _ _ _ (by simpa [h] using weight 0)
    | @fail s e h =>
      obtain ⟨n, weight⟩ := region_weight next header depth s
      exact bounded_run_is_sound next _ _ _ (by simpa [h] using weight 0)
    | @jump s t r h _ ih =>
      obtain ⟨n, weight⟩ := region_weight next header depth s
      obtain ⟨fuel, enough⟩ := every_terminating_trace_has_fuel ih
      exact bounded_run_is_sound next _ _ _ (by simpa [h, enough] using weight fuel)
  · intro trace
    obtain ⟨fuel, enough⟩ := every_terminating_trace_has_fuel trace
    clear trace
    induction fuel using Nat.strongRecOn generalizing s with
    | ind fuel ih =>
      suffices step : ∀ d x, ∀ k ≤ fuel, run next k x = some result →
          match region next header d x with
          | .jump t => Terminates (region next header depth) t result
          | .done v => result = .ok v
          | .fail e => result = .error e by
        have out := step depth s fuel (by omega) enough
        cases hr : region next header depth s with
        | jump t => exact .jump hr (by simpa [hr] using out)
        | done v =>
          simp [hr] at out
          subst result
          exact .done hr
        | fail e =>
          simp [hr] at out
          subst result
          exact .fail hr
      intro d
      induction d with
      | zero =>
        intro x k le ok
        cases k with
        | zero => contradiction
        | succ k =>
          cases hx : next x <;> simp [run, region, hx] at ok ⊢
          · exact ih k (by omega) _ ok
          · exact ok.symm
          · exact ok.symm
      | succ d expand =>
        intro x k le ok
        cases k with
        | zero => contradiction
        | succ k =>
          cases hx : next x with
          | jump t =>
            simp [run, hx] at ok
            cases hh : header t
            · simpa [region, hx, hh] using expand t k (by omega) ok
            · simpa [region, hx, hh] using ih k (by omega) t ok
          | done v => simp [run, region, hx] at ok ⊢; exact ok.symm
          | fail e => simp [run, region, hx] at ok ⊢; exact ok.symm

#print axioms region_terminates_iff
end CoreControl
