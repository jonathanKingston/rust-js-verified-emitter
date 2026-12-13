import Std

/-! Parameter order and branch placement for a checked text Result.
The individual JavaScript guards and the string copy are assumptions. -/
namespace TextResultFlow

inductive Role where
  | text | flag | code

def check (test : Role → Option ε) : List Role → Option ε
  | [] => none
  | role :: rest => match test role with
    | some error => some error
    | none => check test rest

theorem first_failure (test : Role → Option ε) (pre post : List Role)
    (r : Role) (e : ε) (pass : check test pre = none) (stop : test r = some e) :
    check test (pre ++ r :: post) = some e := by
  induction pre with
  | nil => simp [check, stop]
  | cons a rest ih =>
    cases h : test a with
    | some err => simp [check, h] at pass
    | none =>
      have p : check test rest = none := by simpa [check, h] using pass
      simp [check, h, ih p]

def edges (positive : Bool) (yes no : α) : α × α :=
  if positive then (yes, no) else (no, yes)

def selected (flag : Bool) (arms : α × α) : α := if flag then arms.1 else arms.2

theorem select_equivalence (positive flag : Bool) (ok err : α) :
    selected flag (edges positive ok err) = (if flag = positive then ok else err) := by
  cases positive <;> cases flag <;> rfl

def result (positive flag : Bool) (s : String) (code : ε) : Except ε String :=
  selected flag (edges positive (.ok s) (.error code))

theorem retained_code (positive : Bool) (s : String) (code : ε) :
    result positive (!positive) s code = .error code := by
  cases positive <;> rfl

theorem inverted_guard :
    result false true "copy" (17 : UInt32) = .error 17 := by rfl

#print axioms first_failure
#print axioms select_equivalence
#print axioms retained_code
#print axioms inverted_guard
-- Conditional text wrappers share a transfer step. A borrowed success
-- makes one owned value. Failure retires any untransferred owner.
inductive Source where
  | owned | borrowed

def pack (origin : Source) (positive flag : Bool) (s : String)
    (wrap : String → α) (absent : α) : α × Nat × Nat :=
  let success := match origin with
    | .owned => (wrap s,0,0)
    | .borrowed => (wrap s,1,0)
  let failure := match origin with
    | .owned => (absent,0,1)
    | .borrowed => (absent,0,0)
  selected flag (edges positive success failure)

theorem moved_result (positive flag : Bool) (s : String) (n : UInt32) :
    pack .owned positive flag s Except.ok (.error n) =
      (result positive flag s n, 0, if flag = positive then 0 else 1) := by
  cases positive <;> cases flag <;> rfl

theorem copied_option (positive flag : Bool) (s : String) :
    pack .borrowed positive flag s some none =
      (if flag = positive then (some s,1,0) else (none,0,0)) := by
  cases positive <;> cases flag <;> rfl

theorem no_copy_when_absent :
    pack .borrowed false true "" some none = (none,0,0) := by rfl

#print axioms moved_result
#print axioms copied_option
#print axioms no_copy_when_absent

end TextResultFlow
