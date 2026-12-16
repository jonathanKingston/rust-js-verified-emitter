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

/- Checked binary operations after both public argument guards. The key
   names a formal parameter and field. Distinct keys can observe the same
   mutable receiver through σ. The checked operation can itself fail. -/
namespace Arithmetic

abbrev Key := Nat × Nat

variable (read : Key → σ → Except ε α × σ) (op : α → α → Except ε α)

def two (a b : Key) (s : σ) : List Key × Except ε α × σ :=
  match read a s with
  | (.error e, t) => ([a], .error e, t)
  | (.ok x, t) =>
    match read b t with
    | (.error e, u) => ([a, b], .error e, u)
    | (.ok y, u) => ([a, b], op x y, u)

theorem stable_pair (f : Key → α) (a b : Key) (s : σ) :
    two (fun k t => (.ok (f k), t)) op a b s = ([a, b], op (f a) (f b), s) := rfl

theorem first_failed (a b : Key) (s t : σ) (e : ε) (h : read a s = (.error e, t)) :
    two read op a b s = ([a], .error e, t) := by
  simp [two, h]

theorem second_failed (a b : Key) (s t u : σ) (x : α) (e : ε)
    (h : read a s = (.ok x, t)) (k : read b t = (.error e, u)) :
    two read op a b s = ([a, b], .error e, u) := by
  simp [two, h, k]

theorem ordered_pair (a b : Key) (s t u : σ) (x y : α)
    (h : read a s = (.ok x, t)) (k : read b t = (.ok y, u)) :
    two read op a b s = ([a, b], op x y, u) := by
  simp [two, h, k]

end Arithmetic

-- At entry both the argument and the selector have been checked. The
-- unselected path performs no read and cannot raise a getter exception.
def selectField (read : Nat → σ → Except ε α × σ) (b : Bool) (i j : Nat) (s : σ) :
    List Nat × Except ε α × σ :=
  if b then ([i], read i s) else ([j], read j s)

theorem selected_only (read : Nat → σ → Except ε α × σ) (b : Bool) (i j : Nat) (s : σ) :
    selectField read b i j s = ([(if b then i else j)], read (if b then i else j) s) := by
  cases b <;> rfl

namespace Arithmetic
variable {H : Type}

-- A path first reads its receiver. Even when two paths return the same
-- object, each lookup must start with the current state of the parent.
def path (parent : Nat → σ → Except ε H × σ)
    (leaf : H → Nat → σ → Except ε α × σ) (k : Key) (s : σ) : Except ε α × σ :=
  match parent k.1 s with
  | (.error e, t) => (.error e, t)
  | (.ok child, t) => leaf child k.2 t

theorem stable_paths (parent : Nat → H) (leaf : H → Nat → α)
    (op : α → α → Except ε α) (a b : Key) (s : σ) :
    two (path (fun i t => (.ok (parent i), t)) (fun h i t => (.ok (leaf h i), t))) op a b s =
      ([a, b], op (leaf (parent a.1) a.2) (leaf (parent b.1) b.2), s) := rfl

theorem second_parent_failed (parent : Nat → σ → Except ε H × σ)
    (leaf : H → Nat → σ → Except ε α × σ) (op : α → α → Except ε α)
    (a b : Key) (s t u v : σ) (h : H) (x : α) (e : ε)
    (hx : parent a.1 s = (.ok h, t)) (hy : leaf h a.2 t = (.ok x, u))
    (hz : parent b.1 u = (.error e, v)) :
    two (path parent leaf) op a b s = ([a, b], .error e, v) := by
  simp [two, path, hx, hy, hz]

#print axioms stable_paths
#print axioms second_parent_failed
end Arithmetic

end LiveFunctionalFields
