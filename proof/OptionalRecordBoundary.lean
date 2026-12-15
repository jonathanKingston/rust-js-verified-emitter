import Std

/-! State threads the actual observation order through an already checked
Option record match. A getter can replace the payload or raise an exception.
This model starts at the schema validator, before the final two reads. -/
namespace OptionalRecordBoundary

abbrev Read (S E V : Type) := S → S × Except E V

variable {S E R V : Type}
variable (validate : Read S E Bool) (payload : Read S E R)
  (field : R → Read S E V) (fallback : V)

def observe (s : S) : S × Except E V :=
  match validate s with
  | (next, .error e) => (next, .error e)
  | (next, .ok false) => (next, .ok fallback)
  | (next, .ok true) =>
    match payload next with
    | (last, .error e) => (last, .error e)
    | (last, .ok row) => field row last

theorem validation_failed (s next : S) (e : E) (h : validate s = (next, .error e)) :
    observe validate payload field fallback s = (next, .error e) := by simp [observe, h]

theorem absent (s next : S) (h : validate s = (next, .ok false)) :
    observe validate payload field fallback s = (next, .ok fallback) := by simp [observe, h]

theorem payload_failed (s next last : S) (e : E) (h : validate s = (next, .ok true))
    (p : payload next = (last, .error e)) :
    observe validate payload field fallback s = (last, .error e) := by simp [observe, h, p]

theorem bound_field (s next last : S) (r : R) (h : validate s = (next, .ok true))
    (p : payload next = (last, .ok r)) :
    observe validate payload field fallback s = field r last := by simp [observe, h, p]

/-- The guard checks exactly the value already obtained, without rereading. -/
def checked (valid : V → Bool) (invalid : E) (r : R) : Read S E V := fun s =>
  match field r s with
  | (last, .error e) => (last, .error e)
  | (last, .ok v) => (last, if valid v then .ok v else .error invalid)

theorem typed_field (valid : V → Bool) (invalid : E)
    (safe : ∀ r s last v, field r s = (last, .ok v) → valid v = true) :
    checked field valid invalid = field := by
  funext r s
  unfold checked
  rcases h : field r s with ⟨last, e | v⟩
  · rfl
  · simp [safe r s last v h]

def wrap (next : Nat) (r : Option R) : Nat × Option (Nat × Nat × R) :=
  match r with
  | none => (next, none)
  | some row => (next + 2, some (next, next + 1, row))

theorem fresh_pair (next : Nat) (row : R) :
    wrap next (some row) = (next + 2, some (next, next + 1, row)) ∧
    next < next + 1 ∧ next + 1 < (wrap next (some row)).1 := by
  exact ⟨rfl, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

#print axioms validation_failed
#print axioms absent
#print axioms payload_failed
#print axioms bound_field
#print axioms typed_field
#print axioms fresh_pair
-- A record with a scalar Option has the opposite nesting order. Allocate
-- the public record on both branches and a fresh field wrapper for Some.
def output (next : Nat) (v : Option V) : Nat × Nat × Option (Nat × V) :=
  match v with
  | none => (next+1, next, none)
  | some x => (next+2, next, some (next+1, x))

theorem preserve_field (next : Nat) (v : Option V) :
    (output next v).2.2.map Prod.snd = v := by cases v <;> rfl

theorem fresh_output (next : Nat) (v w : Option V) :
    (output next v).2.1 < (output (output next v).1 w).2.1 := by
  cases v <;> cases w <;> simp [output]

theorem false_is_present :
    output 0 (some false) = (2, 0, some (1, false)) := by rfl

#print axioms preserve_field
#print axioms fresh_output
#print axioms false_is_present
end OptionalRecordBoundary
