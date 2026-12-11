import Std

/- Core owned UTF-8 content model. Addresses, allocation failures, destructor
   effects, and JavaScript string semantics are outside these lemmas. -/
namespace CoreOwnedText

structure Owned where
  contents : String

def fromStr (view : String) : Owned := ⟨view⟩
def asStr (text : Owned) : String := text.contents

theorem borrow_constructed (view : String) : asStr (fromStr view) = view := rfl

theorem own_borrowed (value : Owned) : fromStr (asStr value) = value := by
  cases value
  rfl

theorem borrow_constructed_bytes (view : String) :
    (asStr (fromStr view)).toByteArray = view.toByteArray := by
  rw [borrow_constructed]

end CoreOwnedText
#print axioms CoreOwnedText.borrow_constructed
#print axioms CoreOwnedText.own_borrowed
#print axioms CoreOwnedText.borrow_constructed_bytes
