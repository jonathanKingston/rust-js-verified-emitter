import Std

/- General mathematical models for the initial scalar Core IR. These lemmas do
   not prove the Rust validator/interpreter or either frontend implements them. -/
namespace CoreScalar

inductive Trap where
  | overflow | underflow | divisionByZero | explicit
  deriving DecidableEq, Repr

abbrev Outcome := Except Trap Nat

def bounded (bound n : Nat) : Outcome :=
  if n < bound then .ok n else .error .overflow

def add (bound a b : Nat) : Outcome := bounded bound (a + b)
def mul (bound a b : Nat) : Outcome := bounded bound (a * b)
def sub (a b : Nat) : Outcome :=
  if b ≤ a then .ok (a - b) else .error .underflow
def divide (a b : Nat) : Outcome :=
  if b = 0 then .error .divisionByZero else .ok (a / b)
def remainder (a b : Nat) : Outcome :=
  if b = 0 then .error .divisionByZero else .ok (a % b)
def cast (bound value : Nat) : Nat := value % bound

theorem bounded_success {bound n result : Nat}
    (h : bounded bound n = .ok result) : result = n ∧ result < bound := by
  unfold bounded at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem add_preserves_range {bound a b result : Nat}
    (h : add bound a b = .ok result) : result < bound :=
  (bounded_success h).2

theorem mul_preserves_range {bound a b result : Nat}
    (h : mul bound a b = .ok result) : result < bound :=
  (bounded_success h).2

theorem add_overflow {bound a b : Nat} (h : bound ≤ a + b) :
    add bound a b = .error .overflow := by
  simp [add, bounded, Nat.not_lt.mpr h]

theorem mul_overflow {bound a b : Nat} (h : bound ≤ a * b) :
    mul bound a b = .error .overflow := by
  simp [mul, bounded, Nat.not_lt.mpr h]

theorem sub_underflow {a b : Nat} (h : a < b) :
    sub a b = .error .underflow := by
  simp [sub, Nat.not_le.mpr h]

theorem sub_preserves_range {bound a b result : Nat} (ha : a < bound)
    (h : sub a b = .ok result) : result < bound := by
  unfold sub at h
  split at h
  · cases h; exact Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  · cases h

theorem div_zero (a : Nat) : divide a 0 = .error .divisionByZero := by
  simp [divide]

theorem rem_zero (a : Nat) : remainder a 0 = .error .divisionByZero := by
  simp [remainder]

theorem div_preserves_range {bound a b result : Nat} (ha : a < bound)
    (h : divide a b = .ok result) : result < bound := by
  unfold divide at h
  split at h
  · cases h
  · cases h; exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha

theorem rem_preserves_range {bound a b result : Nat} (ha : a < bound)
    (h : remainder a b = .ok result) : result < bound := by
  unfold remainder at h
  split at h
  · cases h
  · cases h; exact Nat.lt_of_le_of_lt (Nat.mod_le a b) ha

theorem cast_preserves_range {bound value : Nat} (hb : 0 < bound) :
    cast bound value < bound := Nat.mod_lt value hb

/- Applies to narrowing/wrapping normalization as well as ordinary casts. -/
theorem wrapping_preserves_range {bound value : Nat} (hb : 0 < bound) :
    value % bound < bound := Nat.mod_lt value hb

theorem widening_identity {small large value : Nat}
    (hv : value < small) (hb : small ≤ large) : cast large value = value := by
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hb)

theorem checked_wrapping_agree_on_success {bound value result : Nat}
    (h : bounded bound value = .ok result) : cast bound value = result := by
  obtain ⟨rfl, hrange⟩ := bounded_success h
  exact Nat.mod_eq_of_lt hrange

/- An error aborts ordered evaluation before any later continuation. -/
theorem first_error {α β : Type} (error : Trap) (later : α → Except Trap β) :
    (Except.error error >>= later) = Except.error error := rfl

def branch {α : Type} (condition : Bool) (yes no : Unit → Except Trap α) :=
  if condition then yes () else no ()

theorem branch_true {α : Type} (yes no : Unit → Except Trap α) :
    branch true yes no = yes () := rfl

theorem branch_false {α : Type} (yes no : Unit → Except Trap α) :
    branch false yes no = no () := rfl

/- Returning Unit discards a successful payload, never the computation's error. -/
def discard {α : Type} : Except Trap α → Except Trap Unit
  | .ok _ => .ok ()
  | .error error => .error error

theorem discard_error {α : Type} (error : Trap) :
    discard (α := α) (.error error) = .error error := rfl

theorem discard_success_iff {α : Type} (value : Except Trap α) :
    discard value = .ok () ↔ ∃ x, value = .ok x := by
  cases value <;> simp [discard]

theorem discard_checked_add (bound a b : Nat) :
    discard (add bound a b) = if a + b < bound then .ok () else .error .overflow := by
  simp only [add, bounded]
  split <;> rfl

theorem discard_branch {α : Type} (condition : Bool) (yes no : Unit → Except Trap α) :
    discard (branch condition yes no) =
      branch condition (fun u => discard (yes u)) (fun u => discard (no u)) := by
  cases condition <;> rfl

#print axioms discard_error
#print axioms discard_success_iff
#print axioms discard_checked_add
#print axioms discard_branch
#print axioms bounded_success
#print axioms add_overflow
#print axioms mul_overflow
#print axioms sub_underflow
#print axioms div_zero
#print axioms rem_zero
#print axioms wrapping_preserves_range
#print axioms checked_wrapping_agree_on_success
#print axioms add_preserves_range
#print axioms mul_preserves_range
#print axioms sub_preserves_range
#print axioms div_preserves_range
#print axioms rem_preserves_range
#print axioms cast_preserves_range
#print axioms widening_identity
#print axioms first_error
#print axioms branch_true
#print axioms branch_false
end CoreScalar
