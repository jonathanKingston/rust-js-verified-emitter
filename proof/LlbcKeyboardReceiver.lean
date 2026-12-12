import Std

/- Source and branch forms after the editing and selector guards. State
   includes any host trace. The continuation runs the key comparisons
   with the original event. This assumes a validated optional-handle
   constructor and does not model JS decoding or authenticate the AST. -/
namespace LlbcKeyboardReceiver

variable {S E K : Type}

def source (event : UInt32) (cast : S × Except E UInt32)
    (readKey : UInt32 → S → S × Except E K)
    (resume : UInt32 → K → S → S × Except E Unit) : S × Except E Unit :=
  match cast with
  | (s, .error e) => (s, .error e)
  | (s, .ok v) =>
    if v = 0 then (s, .ok ()) else
      match readKey v s with
      | (t, .error e) => (t, .error e)
      | (t, .ok key) => resume event key t

def branch (event : UInt32) (cast : S × Except E (Option UInt32))
    (readKey : UInt32 → S → S × Except E K)
    (resume : UInt32 → K → S → S × Except E Unit) : S × Except E Unit :=
  match cast with
  | (s, .error e) => (s, .error e)
  | (s, .ok none) => (s, .ok ())
  | (s, .ok (some v)) =>
    match readKey v s with
    | (t, .error e) => (t, .error e)
    | (t, .ok key) => resume event key t

def convert : S × Except E UInt32 → S × Except E (Option UInt32)
  | (s, .error e) => (s, .error e)
  | (s, .ok v) => (s, .ok (if v = 0 then none else some v))

variable (event : UInt32) (readKey : UInt32 → S → S × Except E K)
    (resume : UInt32 → K → S → S × Except E Unit)

theorem lower (cast : S × Except E UInt32) :
    branch event (convert cast) readKey resume = source event cast readKey resume := by
  rcases cast with ⟨s,e|v⟩
  · rfl
  · by_cases h : v = 0 <;> simp [source, convert, branch, h]

theorem absent (s : S) :
    branch event (convert (s, .ok 0)) readKey resume = (s, .ok ()) := by
  simp [convert, branch]

theorem keyFailure (s t : S) (v : UInt32) (e : E) (h : readKey v s = (t, .error e)) :
    branch event (s, .ok (some v)) readKey resume = (t, .error e) := by
  simp [branch, h]

theorem freshState (s t : S) (v : UInt32) (k : K) (h : readKey v s = (t, .ok k)) :
    branch event (s, .ok (some v)) readKey resume = resume event k t := by
  simp [branch, h]

end LlbcKeyboardReceiver
