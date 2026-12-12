import CompactScanner

/-! Symbolic execution of the structured loops and of the private caller.
The induction variable counts remaining bytes, including the final failed
test separately in the fuel bound. -/
namespace CompactScanner
open JsLoops JsCarriedLoop ScannerJs

def temps (n o b : Nat) : Temps := fun id =>
  if id = 3 then some (o + 1) else if id = 2 then some b else
  if id = 1 then some o else if id = 0 then some n else none

def next (o : Nat) : Option (Nat × Nat) → Except Fault Exit
  | some (p, h) => .ok (.next ⟨p, h, o + 1⟩)
  | none => .error .thrown

theorem add_one (bs : List Nat) (s : State) (env : Temps) (src : Slot)
    (bound : s.read src ≤ u32Max) :
    Op.eval bs s env (.checkedAdd src 1) =
      if s.read src + 1 ≤ u32Max then .ok (s.read src + 1) else .error .thrown := by
  have one : 1 ≤ u32Max := by decide
  simp only [Op.eval, primitive, bound, one, and_self, ite_true]
  split <;> rfl

theorem count (bs : List Nat) (h o b : Nat) (hh : h ≤ u32Max) :
    increment.eval bs ⟨1, h, o⟩ (temps bs.length o b) =
      next o (if h + 1 ≤ u32Max then some (2, h + 1) else none) := by
  rw [increment, Body.eval, add_one _ ⟨1, h, o⟩ _ .y hh]
  change (if h + 1 ≤ u32Max then Except.ok (h + 1) else .error Fault.thrown) >>= _ = _
  by_cases room : h + 1 ≤ u32Max
  · rw [ite_eq_left room, ite_eq_left room]; rfl
  · rw [ite_eq_right room, ite_eq_right room]; rfl

theorem classify_step (r : Route) (bs : List Nat) (p h o b : Nat) (hh : h ≤ u32Max) :
    (classify r).eval bs ⟨p, h, o⟩ (temps bs.length o b) = next o (step p h b) := by
  change (if (b == 10) = false then _ else _) = _
  simp only [step, beq_eq_false_iff_ne]
  by_cases lf : b = 10
  · subst b
    rfl
  rw [ite_eq_left lf, ite_eq_right lf]
  change (if (b == 35) = false then _ else _) = _
  simp only [beq_eq_false_iff_ne]
  by_cases hashByte : b = 35
  · subst b
    change (if (p == 0) = false then _ else _) = _
    simp only [beq_eq_false_iff_ne]
    by_cases zero : p = 0
    · subst p
      rfl
    rw [ite_eq_left zero, ite_eq_right (by simp [zero])]
    rfl
  rw [ite_eq_left hashByte, ite_eq_right (by simp [hashByte])]
  change (if (b == 32) = true then _ else _) = _
  simp only [beq_iff_eq]
  by_cases spaceByte : b = 32
  · subst b
    change (if (p == 1) = true then _ else _) = _
    simp only [beq_iff_eq]
    by_cases one : p = 1
    · subst p
      exact count bs h o 32 hh
    rw [ite_eq_right one, ite_eq_right (by simp [one])]
    rfl
  rw [ite_eq_right spaceByte, ite_eq_right (by simp [spaceByte])]
  rfl

/-- At the exit there is no index conversion, byte read or increment. -/
theorem finish (r : Route) (bs : List Nat) (p h o : Nat) (outside : bs.length ≤ o) :
    (body r).eval bs ⟨p, h, o⟩ (fun _ => none) = .ok (.done p h) := by
  change (if decide (o < bs.length) = true then _ else _) = _
  rw [ite_eq_right (by simp [Nat.not_lt.mpr outside])]
  rfl

theorem iteration (r : Route) (bs : List Nat) (p h o : Nat) (inside : o < bs.length)
    (small : bs.length ≤ u32Max) (hh : h ≤ u32Max) :
    (body r).eval bs ⟨p, h, o⟩ (fun _ => none) = next o (step p h bs[o]) := by
  have cap : o < u32Max := Nat.lt_of_lt_of_le inside small
  change (if decide (o < bs.length) = true then _ else _) = _
  rw [ite_eq_left (decide_eq_true inside)]
  change (if o < u32Max then Except.ok o else .error Fault.thrown) >>= _ = _
  rw [ite_eq_left cap]
  change (match bs[o]? with
    | some b => Except.ok b
    | none => .error Fault.stuck) >>= _ = _
  rw [List.getElem?_eq_getElem inside]
  change Body.eval bs ⟨p, h, o⟩ _ (.bind 3 (.checkedAdd .i 1) (classify r)) = _
  rw [Body.eval, add_one _ ⟨p, h, o⟩ _ .i (Nat.le_of_lt cap)]
  change (if o + 1 ≤ u32Max then Except.ok (o + 1) else .error Fault.thrown) >>= _ = _
  rw [ite_eq_left (show o + 1 ≤ u32Max from cap)]
  exact classify_step r bs p h o bs[o] hh

def result : Option (Nat × Nat) → Except Fault (Nat × Nat)
  | some answer => .ok answer
  | none => .error .thrown

theorem loop (r : Route) (bs : List Nat) (small : bs.length ≤ u32Max) :
    ∀ n o p h k : Nat, o + n = bs.length → h ≤ u32Max →
      run (body r) bs (k + n + 1) ⟨p, h, o⟩ = result (scanBytes (bs.drop o) p h) := by
  intro n
  induction n with
  | zero =>
    intro o p h k len _
    have outside : bs.length ≤ o := by omega
    rw [run, finish r bs p h o outside, List.drop_of_length_le outside]
    rfl
  | succ n ih =>
    intro o p h k len hh
    have inside : o < bs.length := by omega
    rw [run, iteration r bs p h o inside small hh, List.drop_eq_getElem_cons inside, scanBytes]
    cases hs : step p h bs[o] with
    | none => rfl
    | some pair =>
      obtain ⟨p', h'⟩ := pair
      exact ih (o + 1) p' h' k (by omega) (step_bound hh hs)

theorem invoke_zero (r : Route) (f : Nat → Except Fault (Nat × Nat)) :
    invoke f (adapter r) = f 0 := by
  cases r with
  | llbc => rfl
  | aeneas =>
    simp only [adapter, invoke]
    cases f 0 <;> rfl

theorem implements_spec (r : Route) (bs : List Nat) (p h k : Nat)
    (small : bs.length ≤ u32Max) (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    entry r (k + bs.length + 1) (.bytes bs) (.num p) (.num h) =
      resultValue (scanBytes bs p h) := by
  have complete := loop r bs small bs.length 0 p h k (by omega) hh
  rw [List.drop_zero] at complete
  simp only [entry, Nat.not_lt.mpr small, Nat.not_lt.mpr hp, Nat.not_lt.mpr hh, ite_false,
    invoke_zero, complete]
  cases scanBytes bs p h with
  | none => rfl
  | some pair => obtain ⟨_, _⟩ := pair; rfl

end CompactScanner

#print axioms CompactScanner.iteration
#print axioms CompactScanner.finish
#print axioms CompactScanner.implements_spec
