import Std

/-! A scalar kernel checks a full-width index and invokes its scoped host.
A record read captures exactly one row in the post-length state. An append
constructs a fresh named record before invoking push once. -/
namespace LiveRecordVectors

abbrev Step (S E A : Type) := S → Except E A × S

variable {S E R A : Type}
variable (length : Step S E Nat) (row : Nat → Step S E R)
    (field : R → Step S E A) (bounds : E)

def project (i : Nat) (s : S) : Except E A × S :=
  match length s with
  | (.error e, t) => (.error e, t)
  | (.ok n, t) =>
    if i < n then
      match row i t with
      | (.error e, u) => (.error e, u)
      | (.ok r, u) => field r u
    else (.error bounds, t)

theorem captured (i n : Nat) (s t u : S) (r : R)
    (size : length s = (.ok n, t)) (ok : i < n) (read : row i t = (.ok r, u)) :
    project length row field bounds i s = field r u := by
  simp [project, size, ok, read]

theorem empty_or_shrunk (i n : Nat) (s t : S)
    (size : length s = (.ok n, t)) (out : n ≤ i) :
    project length row field bounds i s = (.error bounds, t) := by
  simp [project, size, Nat.not_lt.mpr out]

theorem failed_read (i n : Nat) (s t u : S) (e : E)
    (size : length s = (.ok n, t)) (ok : i < n) (read : row i t = (.error e, u)) :
    project length row field bounds i s = (.error e, u) := by
  simp [project, size, ok, read]

-- A field can be a checked literal or the sole input argument.
def build (a : A) (slots : List (Option A)) : List A :=
  slots.map fun x => x.getD a

theorem argument_position (a : A) (before after : List (Option A)) :
    build a (before ++ none :: after) = build a before ++ a :: build a after := by
  simp [build]

def append (push : Nat → List A → Step S E Unit) (a : A) (slots : List (Option A))
    (next : Nat) (s : S) : Nat × (Except E Unit × S) :=
  (next + 1, push next (build a slots) s)

theorem throw_after_store (push : Nat → List A → Step S E Unit) (a : A)
    (slots : List (Option A)) (next : Nat) (s t : S) (e : E)
    (h : push next (build a slots) s = (.error e, t)) :
    append push a slots next s = (next + 1, .error e, t) := by
  simp [append, h]

-- The splice effect returns an identity and the state left by the
-- operation. Neither success nor an exception entails another row read.
def removeAt (splice : Nat → Step S E R) (i : Nat) (s : S) : Except E R × S :=
  match length s with
  | (.error e, t) => (.error e, t)
  | (.ok n, t) =>
    if i < n then
      match splice i t with
      | (.ok item, u) => (.ok item, u)
      | (.error fault, u) => (.error fault, u)
    else (.error bounds, t)

variable (splice : Nat → Step S E R)

theorem exact_removed (i n : Nat) (s t u : S) (item : R)
    (size : length s = (.ok n, t)) (ok : i < n) (moved : splice i t = (.ok item, u)) :
    removeAt length bounds splice i s = (.ok item, u) := by
  simp [removeAt, size, ok, moved]

theorem remove_failure (i n : Nat) (s t u : S) (fault : E)
    (size : length s = (.ok n, t)) (ok : i < n) (failure : splice i t = (.error fault, u)) :
    removeAt length bounds splice i s = (.error fault, u) := by
  simp [removeAt, size, ok, failure]

theorem no_removal (i n : Nat) (s t : S)
    (size : length s = (.ok n, t)) (out : n ≤ i) :
    removeAt length bounds splice i s = (.error bounds, t) := by
  simp [removeAt, size, Nat.not_lt.mpr out]

#print axioms exact_removed
#print axioms remove_failure
#print axioms no_removal
#print axioms captured
#print axioms empty_or_shrunk
#print axioms failed_read
#print axioms argument_position
#print axioms throw_after_store
end LiveRecordVectors
