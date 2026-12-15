import Std

/-! The ordinary index contract observes length even after a loop guard.
The world includes getter effects. Both failure and success keep the new
world. This local model assumes a full-width natural index and length.
It does not model JS conversion hooks or establish that Oxc prints it. -/
namespace IndexedByteRead

variable {World ErrorToken ByteValue : Type}
abbrev Effect (W E A : Type) := W → W × Except E A

def reference (len : Effect World ErrorToken Nat)
    (byte : Nat → Effect World ErrorToken ByteValue)
    (panic : ErrorToken) (i : Nat) (w : World) : World × Except ErrorToken ByteValue :=
  match len w with
  | (next, .error e) => (next, .error e)
  | (next, .ok n) => if n ≤ i then (next, .error panic) else byte i next

def checked (len : Effect World ErrorToken Nat)
    (byte : Nat → Effect World ErrorToken ByteValue)
    (panic : ErrorToken) (i : Nat) (w : World) : World × Except ErrorToken ByteValue :=
  match len w with
  | (next, .error e) => (next, .error e)
  | (next, .ok n) => if i < n then byte i next else (next, .error panic)

variable (len : Effect World ErrorToken Nat)
    (byte : Nat → Effect World ErrorToken ByteValue)
    (panic e : ErrorToken) (i n : Nat) (w next : World)

theorem same_observation : checked len byte panic i w = reference len byte panic i w := by
  unfold checked reference
  rcases h : len w with ⟨_, e | n⟩
  · rfl
  · by_cases bound : i < n
    · simp [bound, Nat.not_le_of_lt bound]
    · simp [bound, Nat.le_of_not_gt bound]

theorem getter_throws (h : len w = (next, .error e)) :
    checked len byte panic i w = (next, .error e) := by
  simp [checked, h]

theorem shrinking_stops (prior : Nat) (_inside : i < prior)
    (h : len w = (next, .ok n)) (shrunk : n ≤ i) :
    checked len byte panic i w = (next, .error panic) := by
  simp [checked, h, Nat.not_lt.mpr shrunk]

theorem read_after_getter (h : len w = (next, .ok n)) (bound : i < n) :
    checked len byte panic i w = byte i next := by
  simp [checked, h, bound]

theorem stable_reuse (h : len w = (w, .ok n)) (bound : i < n) :
    checked len byte panic i w = byte i w :=
  read_after_getter len byte panic i n w w h bound

theorem shrinking_counterexample :
    let getLen : Effect Nat Unit Nat := fun w => (w + 1, .ok 0)
    let getByte : Nat → Effect Nat Unit Nat := fun _ w => (w, .ok 35)
    checked getLen getByte () 0 2 ≠ getByte 0 2 := by
  dsimp only
  intro h
  have impossible : (3 : Nat) = 2 := congrArg Prod.fst h
  contradiction

#print axioms same_observation
#print axioms getter_throws
#print axioms shrinking_stops
#print axioms read_after_getter
#print axioms stable_reuse
#print axioms shrinking_counterexample
end IndexedByteRead
