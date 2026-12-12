import Std

/- Normalized decision and store for a checked text producer. S may include
   the entire host trace. An ordinary Rust error and an escaping host failure
   remain distinct. Assumes the authenticated labels, tags, comparison calls
   and captured destination. No claim about LLBC parsing or JS execution. -/
namespace LlbcCheckedSelection

variable {S T E X A : Type}

structure Cases (A : Type) where
  first : A
  second : A
  fallback : A
  onError : A

abbrev Read (S T E X : Type) := S → S × Except X (Except E T)
abbrev Compare (S T X : Type) := S → T → S × Except X Bool
abbrev Store (S A X : Type) := S → A → S × Except X Unit

variable (tags : Cases A) (read : Read S T E X) (p q : Compare S T X)

def source (put : Store S A X) (s : S) : S × Except X Unit :=
  match read s with
  | (h, .error e) => (h, .error e)
  | (h, .ok (.error _)) => put h tags.onError
  | (h, .ok (.ok t)) =>
    match p h t with
    | (i, .error e) => (i, .error e)
    | (i, .ok true) => put i tags.first
    | (i, .ok false) =>
      match q i t with
      | (j, .error e) => (j, .error e)
      | (j, .ok true) => put j tags.second
      | (j, .ok false) => put j tags.fallback

def decide (s : S) : S × Except X A :=
  match read s with
  | (h, .error e) => (h, .error e)
  | (h, .ok (.error _)) => (h, .ok tags.onError)
  | (h, .ok (.ok t)) =>
    match p h t with
    | (i, .error e) => (i, .error e)
    | (i, .ok true) => (i, .ok tags.first)
    | (i, .ok false) =>
      match q i t with
      | (j, .error e) => (j, .error e)
      | (j, .ok b) => (j, .ok (if b then tags.second else tags.fallback))

def lowered (put : Store S A X) (s : S) : S × Except X Unit :=
  match decide tags read p q s with
  | (h, .error e) => (h, .error e)
  | (h, .ok tag) => put h tag

-- Applies separately to a fresh owned record and an already captured live
-- record, with arbitrary writes, including a setter that itself throws.
theorem preserve (put : Store S A X) (s : S) :
    lowered tags read p q put s = source tags read p q put s := by
  unfold lowered decide source
  obtain ⟨h, e | (err | t)⟩ := read s
  · rfl
  · rfl
  · dsimp only
    obtain ⟨i, e | (_ | _)⟩ := p h t
    · rfl
    · dsimp only
      obtain ⟨j, e | (_ | _)⟩ := q i t <;> rfl
    · rfl

theorem error_arm (put : Store S A X) (s h : S) (e : E)
    (bad : read s = (h, .ok (.error e))) :
    lowered tags read p q put s = put h tags.onError := by
  simp [lowered, decide, bad]

theorem escape (put : Store S A X) (s h : S) (e : X)
    (bad : decide tags read p q s = (h, .error e)) :
    lowered tags read p q put s = (h, .error e) := by
  simp [lowered, bad]

end LlbcCheckedSelection

#print axioms LlbcCheckedSelection.preserve
#print axioms LlbcCheckedSelection.error_arm
#print axioms LlbcCheckedSelection.escape
