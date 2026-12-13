import CoreScalar
import CoreArrays

namespace LlbcFixedArray

/- Model the closed literal lookup after the u32 boundary check. The private
   receiver has no writes, so the value of an immediately consumed loan is
   the element at the checked index. The LLBC shape and emitted bytes have
   separate executable checks. -/
open CoreArrays

def lookup (values : List α) (modulus input : Nat) : Except Error α :=
  checkedIndex values.length (CoreScalar.cast modulus input) >>= get values

theorem lookup_agrees (values : List α) (modulus input : Nat)
    (word : input < 4294967296) (width : 4294967296 ≤ modulus) :
    lookup values modulus input = get values input := by
  unfold lookup
  rw [CoreScalar.widening_identity word width]
  by_cases h : input < values.length
  · simp only [checkedIndex, ite_eq_left h]
    rfl
  · rw [bounds_before_conversion _ _ _ (Nat.le_of_not_gt h),
      get_out_of_bounds _ _ (Nat.le_of_not_gt h)]

theorem both_profiles (values : List α) (input : Nat) (word : input < 4294967296) :
    lookup values (2 ^ 32) input = lookup values (2 ^ 64) input := by
  rw [lookup_agrees values _ input word (by decide),
      lookup_agrees values _ input word (by decide)]

theorem outside_stops_before_read (values : List α) (modulus input : Nat)
    (word : input < 4294967296) (width : 4294967296 ≤ modulus)
    (outside : values.length ≤ input) (later : α → Except Error β) :
    (lookup values modulus input >>= later) = .error .indexOutOfBounds := by
  rw [lookup_agrees values _ input word width, get_out_of_bounds _ _ outside]
  rfl

/- An index expression may fail before the read. The remaining scalar code
   (including another read) only runs after a successful checked copy. -/
inductive Failure where
  | arithmetic (cause : CoreScalar.Trap)
  | bounds

def evaluate (compute : CoreScalar.Outcome) (read : Nat → Except Error α)
    (later : α → Except Failure β) : Except Failure β :=
  match compute with
  | .error e => .error (.arithmetic e)
  | .ok index =>
    match read index with
    | .error _ => .error .bounds
    | .ok value => later value

theorem composed_read (values : List α) (modulus : Nat) (compute : CoreScalar.Outcome)
    (later : α → Except Failure β) (width : 4294967296 ≤ modulus)
    (word : ∀ i, compute = .ok i → i < 4294967296) :
    evaluate compute (lookup values modulus) later =
      evaluate compute (get values) later := by
  cases compute with
  | error _ => rfl
  | ok i =>
    simp only [evaluate, lookup_agrees _ _ _ (word i rfl) width]

theorem offset_overflow_first (values : List α) (modulus : Nat)
    (later : α → Except Failure β) :
    evaluate (CoreScalar.add 4294967296 4294967295 1) (lookup values modulus) later =
      .error (.arithmetic .overflow) := by
  rw [CoreScalar.add_overflow (by decide)]
  rfl

theorem two_reads (xs ys : List α) (i j modulus : Nat)
    (wi : i < 4294967296) (wj : j < 4294967296) (width : 4294967296 ≤ modulus)
    (combine : α → α → Except Failure β) :
    evaluate (.ok i) (lookup xs modulus) (fun x =>
        evaluate (.ok j) (lookup ys modulus) (combine x)) =
    evaluate (.ok i) (get xs) (fun x =>
        evaluate (.ok j) (get ys) (combine x)) := by
  unfold evaluate
  simp only [lookup_agrees _ _ _ wi width, lookup_agrees _ _ _ wj width]

/- Element calculations occur in source order, before the index. Each
   .ok value is private and no later operation can alter the array. -/
def construct (items : List CoreScalar.Outcome) : Except CoreScalar.Trap (List Nat) :=
  match items with
  | [] => .ok []
  | .error cause :: _ => .error cause
  | .ok x :: rest => construct rest >>= fun ys => .ok (x :: ys)

def temporary (items : List CoreScalar.Outcome) (compute : CoreScalar.Outcome)
    (read : List Nat → Nat → Except Error Nat) (later : Nat → Except Failure β) :
    Except Failure β :=
  match construct items with
  | .error cause => .error (.arithmetic cause)
  | .ok values => evaluate compute (read values) later

theorem temporary_agrees (items : List CoreScalar.Outcome) (compute : CoreScalar.Outcome)
    (modulus : Nat) (width : 4294967296 ≤ modulus)
    (word : ∀ i, compute = .ok i → i < 4294967296)
    (later : Nat → Except Failure β) :
    temporary items compute (fun xs => lookup xs modulus) later =
      temporary items compute get later := by
  unfold temporary
  cases construct items with
  | error _ => rfl
  | ok xs => exact composed_read xs modulus compute later width word

theorem first_element_failure (prior : List Nat) (cause : CoreScalar.Trap)
    (rest : List CoreScalar.Outcome) (compute : CoreScalar.Outcome)
    (read : List Nat → Nat → Except Error Nat) (later : Nat → Except Failure β) :
    temporary (prior.map Except.ok ++ .error cause :: rest) compute read later =
      .error (.arithmetic cause) := by
  have fail : construct (prior.map Except.ok ++ .error cause :: rest) = .error cause := by
    induction prior with
    | nil => rfl
    | cons x xs ih =>
      change (construct (xs.map Except.ok ++ .error cause :: rest) >>= (fun ys => Except.ok (x :: ys))) = _
      rw [ih]
      rfl
  unfold temporary
  rw [fail]

#print axioms temporary_agrees
#print axioms first_element_failure

#print axioms composed_read
#print axioms offset_overflow_first
#print axioms two_reads

#print axioms lookup_agrees
#print axioms both_profiles
#print axioms outside_stops_before_read

end LlbcFixedArray
