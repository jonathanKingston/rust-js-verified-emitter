import Std

/-! Scalar Option reads after a successful object/tag check.
A step is one observable getter. The state can include a trace or new
contents. Rechecking the payload is sound on typed observations. We
deliberately make no equality claim for a getter returning an invalid value.
This file models the schedule, not extraction, numeric JS predicates or Oxc. -/
namespace ScalarOptionReads

abbrev Read (S E V : Type) := S → S × Except E V

variable {S E V : Type} (get : Read S E V) (valid : V → Bool) (bad : E)
def guarded : Read S E V := fun state =>
  match get state with
  | (next, .error e) => (next, .error e)
  | (next, .ok v) => (next, if valid v then .ok v else .error bad)

theorem typed_read
    (safe : ∀ s next v, get s = (next, .ok v) → valid v = true) :
    guarded get valid bad = get := by
  funext s
  unfold guarded
  rcases h : get s with ⟨next, e | v⟩
  · rfl
  · simp [safe s next v h]

/-- An observation can validate the input, test a tag, bind the payload or
stop on a trap from a previous scalar computation. -/
inductive Step (E : Type)
  | validate | tag | bindValue | trap (e : E)

def run (read : Read S E V) : List (Step E) → S → S × Except E (List V)
  | [], s => (s, .ok [])
  | .tag :: rest, s => run read rest s
  | .trap e :: _, s => (s, .error e)
  | .validate :: rest, s =>
    match read s with
    | (next, .error e) => (next, .error e)
    | (next, .ok _) => run read rest next
  | .bindValue :: rest, s =>
    match read s with
    | (next, .error e) => (next, .error e)
    | (next, .ok v) =>
      let (last, vs) := run read rest next
      (last, vs.map (v :: ·))

theorem typed_schedule
    (safe : ∀ s next v, get s = (next, .ok v) → valid v = true)
    (steps : List (Step E)) (s : S) :
    run (guarded get valid bad) steps s = run get steps s := by
  rw [typed_read get valid bad safe]

theorem tag_only (s : S) (rest : List (Step E)) :
    run get (.tag :: rest) s = run get rest s := rfl

theorem earlier_trap (s : S) (e : E) (rest : List (Step E)) :
    run get (.trap e :: rest) s = (s, .error e) := rfl

theorem getter_exception (s next : S) (e : E) (rest : List (Step E))
    (h : get s = (next, .error e)) :
    run (guarded get valid bad) (.bindValue :: rest) s = (next, .error e) := by
  simp [run, guarded, h]

theorem late_invalid (s next : S) (v : V) (rest : List (Step E))
    (h : get s = (next, .ok v)) (invalid : valid v = false) :
    run (guarded get valid bad) (.bindValue :: rest) s = (next, .error bad) := by
  simp [run, guarded, h, invalid]

theorem two_matches :
    let increment : Read Nat Unit Nat := fun s => (s+1, .ok (s+1))
    run increment [.validate,.validate,.validate,.tag,.bindValue,.tag,.bindValue] 0 =
      (5, .ok [4,5]) := by rfl

variable {W : Type}

/-- A scalar Some exit constructs its result after binding and computing the
payload. The counter models fresh identity. Inputs use slots below the next
free one. A throwing getter or arithmetic failure leaves the counter alone. -/
def construct (f : V → Except E W) (slot : Nat) (read : Read S E V) (s : S) :
    S × Nat × Except E (Nat × W) :=
  let (next, result) := read s
  match result.bind f with
  | .error e => (next, slot, .error e)
  | .ok w => (next, slot + 1, .ok (slot, w))

theorem checked_constructor (f : V → Except E W) (slot : Nat)
    (safe : ∀ s next v, get s = (next, .ok v) → valid v = true) :
    construct f slot (guarded get valid bad) = construct f slot get := by
  rw [typed_read get valid bad safe]

theorem fresh_constructor (f : V → Except E W) (slot old : Nat) (earlier : old < slot)
    (s next : S) (after id : Nat) (w : W)
    (h : construct f slot get s = (next, after, .ok (id, w))) :
    old ≠ id ∧ id < after := by
  unfold construct at h
  rcases observed : get s with ⟨state, result⟩
  simp only [observed] at h
  split at h
  · cases h
  · cases h
    exact ⟨Nat.ne_of_lt earlier, Nat.lt_succ_self _⟩

theorem constructor_trap (f : V → Except E W) (slot : Nat) (s next : S) (v : V) (e : E)
    (observed : get s = (next, .ok v)) (trap : f v = .error e) :
    construct f slot get s = (next, slot, .error e) := by
  simp [construct, observed, Except.bind, trap]

#print axioms checked_constructor
#print axioms fresh_constructor
#print axioms constructor_trap

#print axioms typed_read
#print axioms typed_schedule
#print axioms tag_only
#print axioms earlier_trap
#print axioms getter_exception
#print axioms late_invalid
#print axioms two_matches
-- The typed model observes raw Core bits. There is no numeric
-- sentinel for None. JavaScript NaN payload equality is not assumed.
def floatOr (fallback : UInt64) (x : Option UInt64) : UInt64 :=
  match x with
  | none => fallback
  | some bits => bits

theorem all_bit_patterns (fallback bits : UInt64) :
    floatOr fallback (some bits) = bits := by rfl

theorem float_absent (fallback : UInt64) :
    floatOr fallback none = fallback := by rfl

theorem float_sign_read :
    let changing : Read Bool Unit UInt64 :=
      fun b => (true, .ok (if b then 0x8000000000000000 else 0))
    run changing [.validate,.tag,.bindValue] false =
        (true, .ok [0x8000000000000000]) := by rfl

#print axioms all_bit_patterns
#print axioms float_absent
#print axioms float_sign_read
end ScalarOptionReads
