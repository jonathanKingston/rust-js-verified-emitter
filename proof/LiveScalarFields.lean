import Std

/- A checked read yields a typed value or an abrupt completion. The
   receiver state includes observable getter and setter effects. -/
namespace LiveScalarFields
variable {S E A : Type}

def modify (read : S → S × Except E A) (change : A → A)
    (write : A → S → S × Except E Unit) (s : S) : S × Except E Unit :=
  match read s with
  | (next, .ok value) => write (change value) next
  | (next, .error e) => (next, .error e)

theorem failed_read (read : S → S × Except E A) (change : A → A)
    (write : A → S → S × Except E Unit) (s next : S) (e : E)
    (failed : read s = (next, .error e)) :
    modify read change write s = (next, .error e) := by
  simp [modify, failed]

theorem flip_live (read : S → S × Except E Bool)
    (write : Bool → S → S × Except E Unit) (s next : S) (b : Bool)
    (got : read s = (next, .ok b)) :
    modify read Bool.not write s = write (!b) next := by
  simp [modify, got]

theorem wrapping_boundary (read : S → S × Except E UInt32)
    (write : UInt32 → S → S × Except E Unit) (s next : S)
    (got : read s = (next, .ok 4294967295)) :
    modify read (fun n => n + 1) write s = write 0 next := by
  unfold modify
  rw [got]
  rfl

def writeRead (write : Bool → S → S × Except E Unit)
    (read : S → S × Except E Bool) (b : Bool) (s : S) :=
  match write b s with
  | (next, .ok ()) => read next
  | (next, .error e) => (next, .error e)

theorem fresh_bool (write : Bool → S → S × Except E Unit)
    (read : S → S × Except E Bool) (b : Bool) (s next : S)
    (stored : write b s = (next, .ok ())) :
    writeRead write read b s = read next := by
  simp [writeRead, stored]

theorem failed_setter (write : Bool → S → S × Except E Unit)
    (read : S → S × Except E Bool) (b : Bool) (s next : S) (e : E)
    (failed : write b s = (next, .error e)) :
    writeRead write read b s = (next, .error e) := by
  simp [writeRead, failed]

-- Both checked argument identities remain live. The source may
-- denote the destination itself at the JavaScript boundary.
def copyField (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat) :=
  modify (read src) id (write dst)

theorem copy_after_get (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat)
    (s next : S) (v : A) (got : read src s = (next, .ok v)) :
    copyField read write dst src s = write dst v next := by
  simp [copyField, modify, *]

theorem alias_copy (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (a : Nat)
    (s next : S) (v : A) (got : read a s = (next, .ok v)) :
    copyField read write a a s = write a v next := by
  exact copy_after_get read write a a s next v got

theorem source_failed (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat)
    (s next : S) (e : E) (failed : read src s = (next, .error e)) :
    copyField read write dst src s = (next, .error e) := by
  simp [copyField, modify, *]

#print axioms copy_after_get
#print axioms alias_copy
#print axioms source_failed
#print axioms failed_read
#print axioms flip_live
#print axioms wrapping_boundary
#print axioms fresh_bool
#print axioms failed_setter
end LiveScalarFields
