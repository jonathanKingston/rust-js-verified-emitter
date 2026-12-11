import Std

/- Model of typed empty values. Vector contents never establish a missing
   element tag. Source ownership and JavaScript array/printing semantics are
   separate from these lemmas. -/
namespace CoreVectorEmpty

structure Sequence where
  elementTag : Nat
  contents : List Nat

def empty (element : Nat) : Sequence := ⟨element, []⟩
def admits (expected : Nat) (value : Sequence) : Prop := value.elementTag = expected

theorem empty_admitted (element : Nat) : admits element (empty element) := rfl

theorem empty_refuses_wrong_tag (expected actual : Nat) (different : actual ≠ expected) :
    ¬ admits expected (empty actual) := different

theorem empty_has_no_elements (element : Nat) : (empty element).contents = [] := rfl

-- The exact standard constructor establishes the success premise of this model.
-- OOM outside the modeled empty operation and arbitrary callees are out of scope.
def runEmpty (element : Nat) : Except Nat Sequence := .ok (empty element)

def withCleanup (result : Except Nat Sequence)
    (cleanup : Nat → Except Nat Sequence) : Except Nat Sequence :=
  match result with
  | .ok value => .ok value
  | .error cause => cleanup cause

theorem empty_skips_unwind_cleanup (element : Nat)
    (cleanup : Nat → Except Nat Sequence) :
    withCleanup (runEmpty element) cleanup = .ok (empty element) := rfl

end CoreVectorEmpty
#print axioms CoreVectorEmpty.empty_admitted
#print axioms CoreVectorEmpty.empty_refuses_wrong_tag
#print axioms CoreVectorEmpty.empty_has_no_elements
#print axioms CoreVectorEmpty.empty_skips_unwind_cleanup
