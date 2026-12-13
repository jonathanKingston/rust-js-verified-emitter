import Std

/- A content model for trimming a sequence using a fixed whitespace predicate.
   The type is generic, so the theorem also applies to a UTF-16 code-unit list.
   Unicode table correspondence, representation, and Oxc are outside this model. -/
namespace CoreStrTrim

def trimEnd (space : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    match trimEnd space xs with
    | [] => if space x then [] else [x]
    | y :: ys => x :: y :: ys

def loop (space : α → Bool) (kept pending : List α) : List α → List α
  | [] => kept
  | x :: next =>
    if space x then
      loop space kept (if kept.isEmpty then [] else pending ++ [x]) next
    else
      loop space (kept ++ pending ++ [x]) [] next

private theorem started (space : α → Bool) (head : α) (kept pending rest : List α) :
    loop space (head :: kept) pending rest =
      (head :: kept) ++
        (match trimEnd space rest with
        | [] => []
        | x :: xs => pending ++ (x :: xs)) := by
  induction rest generalizing head kept pending with
  | nil => simp [loop, trimEnd]
  | cons current next ih =>
    by_cases whitespace : space current = true <;>
      cases trailing : trimEnd space next <;>
        simp [loop, trimEnd, whitespace, trailing, ih, List.append_assoc]

theorem loop_trims_edges (space : α → Bool) (text : List α) :
    loop space [] [] text = trimEnd space (text.dropWhile space) := by
  induction text with
  | nil => rfl
  | cons current rest ih =>
    by_cases whitespace : space current = true
    · simp [loop, List.dropWhile, whitespace, ih]
    · cases trailing : trimEnd space rest <;>
        simp [loop, List.dropWhile, trimEnd, whitespace, trailing, started]

theorem empty_after_trim (space : α → Bool) (text : List α) :
    (loop space [] [] text).isEmpty = true ↔ trimEnd space (text.dropWhile space) = [] := by
  rw [loop_trims_edges]
  cases trimEnd space (text.dropWhile space) <;> simp

-- Both consumers take the slice produced by trim. Copy observes the
-- resulting sequence, and the emptiness test uses that same sequence.
theorem trim_consumers (space : α → Bool) (text : List α) :
    let view := loop space [] [] text
    (view, view.isEmpty) =
      let expected := trimEnd space (text.dropWhile space)
      (expected, expected.isEmpty) := by
  rw [loop_trims_edges]

-- Closed private predicates are placed after the selected public roots.
-- Given the resolved predicate, forwarding preserves its input and outcome.
-- This models index allocation, not the source resolver or JavaScript calls.
def forward (table : List (List α → Except ε Bool)) (slot : Nat)
    (arg : Except ε (List α)) : Option (Except ε Bool) :=
  table[slot]?.map (fun pred => arg.bind pred)

theorem forward_private (roots leaves : List (List α → Except ε Bool))
    (i : Nat) (pred : List α → Except ε Bool) (resolved : leaves[i]? = some pred)
    (arg : Except ε (List α)) :
    forward (roots ++ leaves) (roots.length + i) arg = some (arg.bind pred) := by
  unfold forward
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, resolved]
  rfl

end CoreStrTrim

#print axioms CoreStrTrim.loop_trims_edges
#print axioms CoreStrTrim.empty_after_trim
#print axioms CoreStrTrim.trim_consumers
#print axioms CoreStrTrim.forward_private
