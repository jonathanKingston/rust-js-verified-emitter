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

/- A reborrow in the direct-return fragment reads both fields from one
   immutable view. Trim and replacement are parameters. Their JS and Rust
   implementations, extraction and lifetime validation are outside this model. -/
structure Slice where
  data : String
  bytes : Nat

def borrow (x : String) : Slice := ⟨x, x.utf8ByteSize⟩

def materialize (s : Slice) : Option Owned :=
  if s.bytes = s.data.utf8ByteSize then some (fromStr s.data) else none

theorem returned_view (x : String) :
    materialize (borrow x) = some (fromStr x) := by simp [materialize, borrow]

theorem wrong_length (s : Slice) (h : s.bytes ≠ s.data.utf8ByteSize) :
    materialize s = none := by simp [materialize, h]

-- The branch transfers one complete slice to the common materialization
-- point. The LLBC check must establish the origin of each copy separately.
def chooseView (flag : Bool) (yes no : Slice) : Option Owned :=
  materialize (if flag then yes else no)

theorem choice_content (flag : Bool) (yes no : String) :
    chooseView flag (borrow yes) (borrow no) =
      some (fromStr (if flag then yes else no)) := by
  cases flag <;> exact returned_view _

theorem choice_length (flag : Bool) (yes no : Slice)
    (h : (if flag then yes else no).bytes ≠ (if flag then yes else no).data.utf8ByteSize) :
    chooseView flag yes no = none := wrong_length _ h

#print axioms choice_content
#print axioms choice_length

theorem returned_trim (trim : String → String) (x : String) :
    materialize (borrow (trim (borrow x).data)) = some (fromStr (trim x)) :=
  returned_view (trim x)

/- The replacement is evaluated first, but is the final argument. -/
def invokeReplace (op : String → String → String → String)
    (receiver replacement pattern : Slice) : Owned :=
  fromStr (op receiver.data pattern.data replacement.data)

theorem argument_order (op : String → String → String → String) (x p r : String) :
    asStr (invokeReplace op (borrow x) (borrow r) (borrow p)) = op x p r := by rfl

#print axioms returned_view
#print axioms wrong_length
#print axioms returned_trim
#print axioms argument_order

end CoreOwnedText
#print axioms CoreOwnedText.borrow_constructed
#print axioms CoreOwnedText.own_borrowed
#print axioms CoreOwnedText.borrow_constructed_bytes
