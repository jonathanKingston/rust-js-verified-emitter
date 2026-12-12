import Std

/- Normalized model. The source checker establishes disjoint field indices,
   one fresh accumulator and the order of successful reads and pushes.
   These facts alone do not prove LLBC elaboration, allocation or JS semantics. -/
namespace LlbcPrivateAccumulator

variable {α : Type}

def takeField (slots : Nat → Option α) (moved : Nat) (i : Nat) : Option α :=
  if i = moved then none else slots i

theorem no_second_take (s : Nat → Option α) (i : Nat) :
    takeField s i i = none := by simp [takeField]

theorem tail_still_available (s : Nat → Option α) {item tail : Nat} (h : tail ≠ item) :
    takeField s item tail = s tail := by simp [takeField, h]

def push (cap : Nat) (xs : List α) (x : α) : Option (List α) :=
  if xs.length < cap then some (xs ++ [x]) else none

theorem full (xs : List α) (x : α) {cap : Nat} (h : cap ≤ xs.length) :
    push cap xs x = none := by simp [push, Nat.not_lt.mpr h]

def consume (cap : Nat) (xs : List α) : List α → Option (List α)
  | [] => some xs
  | y :: ys => (push cap xs y).bind fun next => consume cap next ys

theorem preserves_order (cap : Nat) (xs ys : List α)
    (h : xs.length + ys.length ≤ cap) :
    consume cap xs ys = some (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simp [consume]
  | cons y ys ih =>
    simp only [List.length_cons] at h
    have room : xs.length < cap := by omega
    have rest : (xs ++ [y]).length + ys.length ≤ cap := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simp [consume, push, room, ih _ rest]

end LlbcPrivateAccumulator
