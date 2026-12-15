import Std

/-! Two projected indexing operations after a successful public validation.
State includes changes by proxies, including on failure. The selected
receiver is scoped to a single invocation. -/
namespace NestedVectorRead

abbrev Step (S E A : Type) := S → Except E A × S

variable {S E R V : Type} (outer : Step S E Nat) (capture : Nat → Step S E R)
    (inner : R → Step S E Nat) (read : R → Nat → Step S E V) (panic : E)

def index (length : Step S E Nat) (item : Nat → Step S E V) (bounds : E)
    (i : Nat) (s : S) : Except E V × S :=
  match length s with
  | (.error e, t) => (.error e, t)
  | (.ok n, t) => if i < n then item i t else (.error bounds, t)

def nested (i j : Nat) : Step S E V :=
  index outer (fun k t =>
    match capture k t with
    | (.error e, u) => (.error e, u)
    | (.ok row, u) => index (inner row) (read row) panic j u) panic i

def kernel (i j : Nat) (s : S) : Except E V × S :=
  match outer s with
  | (.error e, t) => (.error e, t)
  | (.ok n, t) =>
    if i < n then
      match capture i t with
      | (.error e, u) => (.error e, u)
      | (.ok row, u) =>
        match inner row u with
        | (.error e, v) => (.error e, v)
        | (.ok m, v) => if j < m then read row j v else (.error panic, v)
    else (.error panic, t)

theorem two_indices (i j : Nat) :
    kernel outer capture inner read panic i j = nested outer capture inner read panic i j := by
  rfl

theorem outer_failure (s t : S) (i j n : Nat)
    (size : outer s = (.ok n, t)) (out : n ≤ i) :
    nested outer capture inner read panic i j s = (.error panic, t) := by
  simp [nested, index, size, Nat.not_lt.mpr out]

theorem inner_failure (s t u v : S) (i j n m : Nat) (r : R)
    (size : outer s = (.ok n, t)) (ok : i < n)
    (selected : capture i t = (.ok r, u)) (count : inner r u = (.ok m, v)) (out : m ≤ j) :
    nested outer capture inner read panic i j s = (.error panic, v) := by
  simp [nested, index, size, ok, selected, count, Nat.not_lt.mpr out]

theorem inner_throw (s t u v : S) (i j n : Nat) (r : R) (e : E)
    (size : outer s = (.ok n, t)) (ok : i < n)
    (selected : capture i t = (.ok r, u)) (stop : inner r u = (.error e, v)) :
    nested outer capture inner read panic i j s = (.error e, v) := by
  simp [nested, index, size, ok, selected, stop]

#print axioms two_indices
#print axioms outer_failure
#print axioms inner_failure
#print axioms inner_throw
end NestedVectorRead
