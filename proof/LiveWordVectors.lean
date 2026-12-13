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
end LiveWordVectors
