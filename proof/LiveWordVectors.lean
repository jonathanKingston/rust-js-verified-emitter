import Std

/-! A caller owns a single receiver for each invocation. The state includes
any changes made by getters, setters and push, even when they throw. -/
namespace LiveWordVectors

abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def bindStep (op : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match op s with
    | (.ok value, t) => next value t
    | (.error e, t) => (.error e, t)

def readAt (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (index : Nat) : Step σ ε α :=
  bindStep length fun n t => if index < n then read index t else (.error bounds, t)

theorem checked_read (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (index n : Nat) (s t : σ) (size : length s = (.ok n, t)) (ok : index < n) :
    readAt length read bounds index s = read index t := by
  simp [readAt, bindStep, size, ok]

theorem shortened (guard : Step σ ε Unit) (length : Step σ ε Nat)
    (read : Nat → Step σ ε α) (bounds : ε) (index n : Nat) (s t u : σ)
    (accepted : guard s = (.ok (), t)) (size : length t = (.ok n, u))
    (outside : n ≤ index) :
    bindStep guard (fun _ => readAt length read bounds index) s = (.error bounds, u) := by
  simp [readAt, bindStep, accepted, size, Nat.not_lt.mpr outside]

theorem length_throw (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds token : ε) (index : Nat) (s t : σ) (stop : length s = (.error token, t)) :
    readAt length read bounds index s = (.error token, t) := by
  simp [readAt, bindStep, stop]

-- The public result is the receiver or Unit. Neither observes the push result.
def push (invoke : α → Nat → Step σ ε Unit) (receiver : α) (value : Nat)
    (result : β) : Step σ ε β :=
  bindStep (invoke receiver value) fun _ t => (.ok result, t)

theorem owned (invoke : α → Nat → Step σ ε Unit) (receiver : α) (value : Nat)
    (s t : σ) (done : invoke receiver value s = (.ok (), t)) :
    push invoke receiver value receiver s = (.ok receiver, t) := by
  simp [push, bindStep, done]

theorem borrowed (invoke : α → Nat → Step σ ε Unit) (receiver : α) (value : Nat)
    (s t : σ) (done : invoke receiver value s = (.ok (), t)) :
    push invoke receiver value () s = (.ok (), t) := by
  simp [push, bindStep, done]

theorem committed_throw (invoke : α → Nat → Step σ ε Unit) (receiver : α) (value : Nat)
    (result : β) (s t : σ) (token : ε) (stop : invoke receiver value s = (.error token, t)) :
    push invoke receiver value result s = (.error token, t) := by
  simp [push, bindStep, stop]

#print axioms checked_read
#print axioms shortened
#print axioms length_throw
#print axioms owned
#print axioms borrowed
#print axioms committed_throw
-- The accepted LLBC caller widens a u32 argument to usize before the
-- live Index call. The source width bound is exclusive, even at MAX.
def widen (i : Nat) (wide : Bool) : Nat :=
  i % (if wide then 4294967296 * 4294967296 else 4294967296)

theorem argument_read (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds : ε) (i : Nat) (wide : Bool) (word : i < 4294967296) :
    readAt length read bounds (widen i wide) = readAt length read bounds i := by
  have h : widen i wide = i := by
    unfold widen
    apply Nat.mod_eq_of_lt
    cases wide <;> simp <;> omega
  rw [h]

theorem last_word (wide : Bool) : widen 4294967295 wide = 4294967295 := by
  cases wide <;> decide

theorem read_failure (length : Step σ ε Nat) (read : Nat → Step σ ε α)
    (bounds token : ε) (i n : Nat) (s t u : σ) (size : length s = (.ok n, t))
    (inside : i < n) (failed : read i t = (.error token, u)) :
    readAt length read bounds i s = (.error token, u) := by
  rw [checked_read length read bounds i n s t size inside, failed]

#print axioms argument_read
#print axioms last_word
#print axioms read_failure
end LiveWordVectors
