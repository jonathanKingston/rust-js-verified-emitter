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

/- An initialized local is moved into the return slot before conditional
cleanup. A stale local would run a release, even with the same contents. -/
def moveOut (source : Option Owned) : Option (Owned × Option Owned) :=
  match source with
  | none => none
  | some value => some (value, none)

def finishMove {S : Type} (release : S → Owned → S)
    (state : S) (source : Option Owned) : S × Option Owned :=
  match moveOut source with
  | none => (state, none)
  | some (result, old) =>
    (match old with
     | none => state
     | some remaining => release state remaining, some result)

theorem moved_cleanup {S : Type} (release : S → Owned → S) (s : S) (text : Owned) :
    finishMove release s (some text) = (s, some text) := by rfl

theorem initialized_result {S : Type} (release : S → Owned → S) (s next : S)
    (input : Option Owned) (text : Owned)
    (h : finishMove release s input = (next, some text)) :
    input = some text ∧ next = s := by
  cases input with
  | none => cases h
  | some value =>
    rw [moved_cleanup] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem reborrow_empty (s : String) :
    (asStr (fromStr s)).isEmpty = s.isEmpty := by
  rw [borrow_constructed]

#print axioms moved_cleanup
#print axioms initialized_result
#print axioms reborrow_empty

end CoreOwnedText
#print axioms CoreOwnedText.borrow_constructed
#print axioms CoreOwnedText.own_borrowed
#print axioms CoreOwnedText.borrow_constructed_bytes
