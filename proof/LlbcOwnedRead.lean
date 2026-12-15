/- A closed storage lookup forwards the borrowed key and decodes at most
   once. The state includes earlier effects, including on exceptions.
   This model proves the branch and loop obligations independently of
   LLBC site matching and JavaScript representation. -/
import Lean

namespace LlbcOwnedRead

inductive Outcome (σ ε α : Type) where
  | value (a : α) (s : σ)
  | thrown (e : ε) (s : σ)

variable {σ ε δ α β : Type}

def read (decode : String → σ → Outcome σ ε (Option α))
    (restore : α → σ → Outcome σ ε β) (empty : σ → Outcome σ ε β)
    (v : Outcome σ ε (Except δ (Option String))) : Outcome σ ε β :=
  match v with
  | .thrown e s => .thrown e s
  | .value result s =>
    let text := match result with
      | .ok text => text
      | .error _ => none
    let saved := match text with
      | some input => decode input s
      | none => .value none s
    match saved with
    | .thrown e s' => .thrown e s'
    | .value none s' => empty s'
    | .value (some item) s' => restore item s'

theorem branches (decode : String → σ → Outcome σ ε (Option α))
    (restore : α → σ → Outcome σ ε β) (empty : σ → Outcome σ ε β)
    (v : Outcome σ ε (Except δ (Option String))) :
    read decode restore empty v =
      match v with
      | .thrown e s => .thrown e s
      | .value (.error _) s | .value (.ok none) s => empty s
      | .value (.ok (some text)) s =>
        match decode text s with
        | .thrown e s' => .thrown e s'
        | .value none s' => empty s'
        | .value (some item) s' => restore item s' := by
  cases v with
  | thrown => rfl
  | value result s =>
    cases result with
    | error => rfl
    | ok text => cases text <;> rfl

def cap : Nat := 4294967295

/-- At an accepted row, the output length cannot exceed the previous ID.
    A strict ID increase below nextId leaves space for both checked steps. -/
theorem append_safe (previous id nextId cursor : Nat) (rows : List α) (row : α)
    (count : rows.length = cursor) (prefixBound : cursor ≤ previous)
    (ordered : previous < id) (valid : id < nextId) (width : nextId ≤ cap) :
    rows.length < cap ∧ cursor + 1 ≤ cap ∧
    (rows ++ [row]).length = cursor + 1 ∧ cursor + 1 ≤ id := by
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

def walk (index : α → Nat) (accept : α → Bool) (copy : α → β)
    (limit : Nat) (checked : Bool) (previous : Nat) (out : List β) :
    List α → Option (List β)
  | [] => some out
  | x :: rest =>
    if previous < index x ∧ index x < limit ∧ accept x = true then
      if checked = true ∧ cap ≤ out.length then none
      else walk index accept copy limit checked (index x) (out ++ [copy x]) rest
    else none

/-- The checked loop produces the same ordered prefix or rejects the
    entire snapshot. No claim is made about an arbitrary live JS array. -/
theorem walk_agrees (index : α → Nat) (accept : α → Bool) (copy : α → β)
    (limit : Nat) (width : limit ≤ cap) (previous : Nat) (out : List β)
    (bound : out.length ≤ previous) (input : List α) :
    walk index accept copy limit true previous out input =
    walk index accept copy limit false previous out input := by
  induction input generalizing previous out with
  | nil => rfl
  | cons x xs ih =>
    by_cases ok : previous < index x ∧ index x < limit ∧ accept x = true
    · have facts := append_safe previous (index x) limit out.length out (copy x) rfl bound ok.1 ok.2.1 width
      have smaller : ¬ cap ≤ out.length := by omega
      have next : (out ++ [copy x]).length ≤ index x := by omega
      simpa only [walk, ite_eq_left ok, smaller, and_false, ite_false] using ih (index x) (out ++ [copy x]) next
    · simp only [walk, ite_eq_right ok]

#print axioms branches
#print axioms append_safe
#print axioms walk_agrees
end LlbcOwnedRead
