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
-- The array used by Index is a fresh field observation *after* the
-- schema guard. Keep the new array across its length check and read.
variable {V : Type}
variable (getVec : Step S E V) (len : V → Step S E Nat) (read : V → Nat → Step S E A)

def fieldIndex (i : Nat) (s : S) : Except E A × S :=
  match getVec s with
  | (.error e, t) => (.error e, t)
  | (.ok v, t) =>
    match len v t with
    | (.error e, u) => (.error e, u)
    | (.ok n, u) =>
      if i < n then read v i u else (.error bounds, u)

theorem fresh_array (i n : Nat) (s t u : S) (v : V)
    (got : getVec s = (.ok v, t)) (size : len v t = (.ok n, u)) (ok : i < n) :
    fieldIndex bounds getVec len read i s = read v i u := by
  simp [fieldIndex, got, size, ok]

theorem changed_length (i n : Nat) (s t u : S) (v : V)
    (got : getVec s = (.ok v, t)) (size : len v t = (.ok n, u)) (out : n ≤ i) :
    fieldIndex bounds getVec len read i s = (.error bounds, u) := by
  simp [fieldIndex, got, size, Nat.not_lt.mpr out]

theorem projection_exception (i : Nat) (s t : S) (e : E)
    (failed : getVec s = (.error e, t)) :
    fieldIndex bounds getVec len read i s = (.error e, t) := by
  simp [fieldIndex, failed]

-- A moved vector is released by the present arm. Its former Option
-- owner holds no live payload at either exit. The no-op drops here
-- assume a primitive vector and the checked generated destructors.
def optionalIndex (present : Bool) (fallback : A) (access : Step S E A)
    (s : S) : Except E A × S :=
  if present then access s else (.ok fallback, s)

theorem absent_skips (a : A) (access : Step S E A) (s : S) :
    optionalIndex false a access s = (.ok a, s) := by
  simp [optionalIndex]

theorem present_uses_borrow (a : A) (i : Nat) (s : S) :
    optionalIndex true a (fieldIndex bounds getVec len read i) s =
      fieldIndex bounds getVec len read i s := by
  simp [optionalIndex]

-- State after a failed access is observable even on unwind.
theorem optional_failure (a : A) (access : Step S E A) (s t : S) (e : E)
    (failed : access s = (.error e, t)) :
    optionalIndex true a access s = (.error e, t) := by
  simp [optionalIndex, failed]


-- In particular a present Boolean is never replaced by the default.
theorem optional_flag (fallback : Bool) (access : Step S E Bool) (s t : S)
    (value : Bool) (got : access s = (.ok value, t)) :
    optionalIndex true fallback access s = (.ok value, t) := by
  simp [optionalIndex, got]

theorem false_is_present :
    optionalIndex true true (fun n : Nat => ((Except.ok false : Except Bool Bool), n + 1)) 0 =
      (.ok false, 1) := by rfl

#print axioms optional_flag
#print axioms false_is_present

#print axioms absent_skips
#print axioms present_uses_borrow
#print axioms optional_failure
#print axioms fresh_array
#print axioms changed_length
#print axioms projection_exception
#print axioms captured
#print axioms empty_or_shrunk
#print axioms failed_read
#print axioms argument_position
#print axioms throw_after_store
end LiveRecordVectors
