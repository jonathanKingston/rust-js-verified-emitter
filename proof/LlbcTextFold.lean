import Std

/- The lifetime checker permits the text fold only on an immutable, private
   vector with a checked row loan. This lemma relates the repeated indexed
   observations of one row to consuming its value once. It assumes the
   source index and increment stay in range. Host getters do not satisfy
   the premise and JS allocation and LLBC validation remain separate. -/
namespace LlbcTextFold

variable {A B T : Type}

structure Row (A B T : Type) where
  number : A
  tag : B
  title : T

abbrev Text := List Char

def reads (rows : List (Row A B T)) (i : Nat) : Option (A × B × T) := do
  let tag := (← rows[i]?).tag
  let number := (← rows[i]?).number
  let title := (← rows[i]?).title
  return (number, tag, title)

theorem same_row (rows : List (Row A B T)) (i : Nat) :
    reads rows i = rows[i]?.map (fun r => (r.number, r.tag, r.title)) := by
  unfold reads
  cases rows[i]? <;> rfl

def loop (piece : Nat → A × B × T → Text) (rows : List (Row A B T))
    (i : Nat) (acc : Text) : Nat → Option Text
  | 0 => some acc
  | n + 1 => do
    let fields ← reads rows i
    loop piece rows (i + 1) (acc ++ piece i fields) n

theorem prefix_preserved (piece : Nat → A × B × T → Text)
    (rows : List (Row A B T)) (i : Nat) (acc : Text) (n : Nat) :
    loop piece rows i acc n = (loop piece rows i [] n).map (acc ++ ·) := by
  induction n generalizing i acc with
  | zero => simp [loop]
  | succ n ih =>
    simp only [loop]
    cases h : reads rows i with
    | none => rfl
    | some fields =>
      change loop piece rows (i+1) (acc ++ piece i fields) n = (loop piece rows (i+1) (piece i fields) n).map (acc ++ ·)
      rw [ih (i+1) (acc ++ piece i fields), ih (i+1) (piece i fields)]
      cases loop piece rows (i+1) [] n <;> simp

end LlbcTextFold
