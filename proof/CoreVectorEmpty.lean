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

end CoreVectorEmpty
#print axioms CoreVectorEmpty.empty_admitted
#print axioms CoreVectorEmpty.empty_refuses_wrong_tag
#print axioms CoreVectorEmpty.empty_has_no_elements
