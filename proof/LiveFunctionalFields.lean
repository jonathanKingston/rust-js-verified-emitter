/- A model of the read-only functional product boundary. The public shape
   check has already succeeded. The model keeps a trace of every subsequent
   projection and threads the receiver's state even across boolean guards.
   It does not model extraction, guard code or JS printing. -/
namespace LiveFunctionalFields

inductive Tree (α : Type) where
  | literal (value : α)
  | field (index : Nat)
  | branch (index : Nat) (yes no : Tree α)

variable {α σ ε : Type}

def owned (flag : Nat → Bool) (value : Nat → α) : Tree α → α
  | .literal v => v
  | .field i => value i
  | .branch i y n => if flag i then owned flag value y else owned flag value n

/-- A failed getter preserves its exception and prevents all subsequent reads. -/
def live (flag : Nat → σ → Except ε Bool × σ) (value : Nat → σ → Except ε α × σ) :
    Tree α → σ → List Nat × Except ε α × σ
  | .literal v, s => ([], .ok v, s)
  | .field i, s => ([i], value i s)
  | .branch i y n, s =>
    match flag i s with
    | (.error e, t) => ([i], .error e, t)
    | (.ok b, t) =>
      let next := if b then live flag value y t else live flag value n t
      (i :: next.1, next.2)

theorem stable (flag : Nat → Bool) (value : Nat → α) (tree : Tree α) (s : σ) :
    (live (ε := ε) (fun i t => (.ok (flag i), t)) (fun i t => (.ok (value i), t)) tree s).2 =
      (.ok (owned flag value tree), s) := by
  induction tree with
  | literal | field => rfl
  | branch i y n hy hn => cases h : flag i <;> simp [live, owned, h, hy, hn]

theorem failed_guard (flag : Nat → σ → Except ε Bool × σ)
    (value : Nat → σ → Except ε α × σ) (i : Nat) (y n : Tree α) (s t : σ) (e : ε)
    (h : flag i s = (.error e, t)) :
    live flag value (.branch i y n) s = ([i], .error e, t) := by
  simp [live, h]

theorem short_circuit (read : Nat → σ → Except ε Bool × σ) (a b : Nat) (s t : σ) (x : Bool)
    (h : read a s = (.ok x, t)) :
    live read read (.branch a (.field b) (.literal false)) s =
      if x then ([a, b], read b t) else ([a], .ok false, t) := by
  cases x <;> simp [live, h]

end LiveFunctionalFields
