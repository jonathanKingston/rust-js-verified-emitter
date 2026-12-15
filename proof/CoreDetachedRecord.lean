import Std

/- The live traversal can re-read a different vector or throw on any step.
   State carries the observation trace. A successful step yields a detached
   row, or the end of the loop. There is no stability premise on the input.
   The correspondence premise covers only the scalar data domain. The
   implementation of a step, JS type guards and Oxc printing are separate. -/
namespace CoreDetachedRecord

variable {S E Row Raw : Type}

def collect (step : S → S × Except E (Option Row)) (exhausted : E) :
    Nat → S → S × Except E (List Row)
  | 0, s => (s, .error exhausted)
  | n+1, s =>
    match step s with
    | (t, .error e) => (t, .error e)
    | (t, .ok none) => (t, .ok [])
    | (t, .ok (some row)) =>
      match collect step exhausted n t with
      | (u, .error e) => (u, .error e)
      | (u, .ok rows) => (u, .ok (row :: rows))

def stage (pack : Row → Raw) (step : S → S × Except E (Option Row)) (s : S) :
    S × Except E (Option Raw) :=
  match step s with
  | (t, .error e) => (t, .error e)
  | (t, .ok row) => (t, .ok (row.map pack))

def finish (decode : Raw → Option Row) (invalid : E) :
    S × Except E (List Raw) → S × Except E (List Row)
  | (s, .error e) => (s, .error e)
  | (s, .ok raw) =>
    match raw.mapM decode with
    | some rows => (s, .ok rows)
    | none => (s, .error invalid)

theorem ordered (step : S → S × Except E (Option Row)) (pack : Row → Raw)
    (exhausted : E) (n : Nat) (s : S) :
    collect (stage pack step) exhausted n s =
      match collect step exhausted n s with
      | (t, .error e) => (t, .error e)
      | (t, .ok rows) => (t, .ok (rows.map pack)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [collect, stage]
    cases hs : step s with
    | mk t r =>
      cases r with
      | error => rfl
      | ok value =>
        cases value with
        | none => rfl
        | some row =>
          simp only [Option.map_some, ih]
          cases collect step exhausted n t with
          | mk u outcome => cases outcome <;> rfl

theorem roundtrip (pack : Row → Raw) (decode : Raw → Option Row)
    (valid : ∀ row, decode (pack row) = some row) (rows : List Row) :
    (rows.map pack).mapM decode = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [List.mapM_cons, valid, ih]

theorem same_history (step : S → S × Except E (Option Row)) (pack : Row → Raw)
    (decode : Raw → Option Row) (valid : ∀ row, decode (pack row) = some row)
    (exhausted invalid : E) (n : Nat) (s : S) :
    finish decode invalid (collect (stage pack step) exhausted n s) =
      collect step exhausted n s := by
  rw [ordered]
  cases collect step exhausted n s with
  | mk t outcome =>
    cases outcome with
    | error => rfl
    | ok rows => simp [finish, roundtrip pack decode valid]

theorem malformed (decode : Raw → Option Row) (invalid : E) (s : S)
    (rows : List Raw) (bad : rows.mapM decode = none) :
    finish decode invalid (s, .ok rows) = (s, .error invalid) := by
  simp [finish, bad]

end CoreDetachedRecord

#print axioms CoreDetachedRecord.ordered
#print axioms CoreDetachedRecord.roundtrip
#print axioms CoreDetachedRecord.same_history
#print axioms CoreDetachedRecord.malformed
