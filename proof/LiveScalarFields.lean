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
-- The numerical operation is a parameter. A setter can transform the
-- value it stores. Its effects survive even when reading back fails.
def updateThenRead (load : S → S × Except E A) (change : A → A)
    (store : A → S → S × Except E Unit) (s : S) : S × Except E A :=
  match modify load change store s with
  | (after, .ok ()) => load after
  | (after, .error e) => (after, .error e)

theorem updated_fresh (load : S → S × Except E A) (change : A → A)
    (store : A → S → S × Except E Unit) (s t u : S) (v : A)
    (got : load s = (t, .ok v)) (put : store (change v) t = (u, .ok ())) :
    updateThenRead load change store s = load u := by
  simp [updateThenRead, modify, got, put]

theorem updated_failed (load : S → S × Except E A) (change : A → A)
    (store : A → S → S × Except E Unit) (s t u : S) (v : A) (e : E)
    (got : load s = (t, .ok v)) (failed : store (change v) t = (u, .error e)) :
    updateThenRead load change store s = (u, .error e) := by
  simp [updateThenRead, modify, got, failed]

theorem updated_read_throws (load : S → S × Except E A) (change : A → A)
    (store : A → S → S × Except E Unit) (s t u w : S) (v : A) (e : E)
    (got : load s = (t, .ok v)) (put : store (change v) t = (u, .ok ()))
    (failed : load u = (w, .error e)) :
    updateThenRead load change store s = (w, .error e) := by
  rw [updated_fresh load change store s t u v got put, failed]

theorem transformed_setter :
    updateThenRead (E := Unit) (fun n : Nat => (n, .ok n)) (· + 1)
      (fun v _ => (v * 2, .ok ())) 3 = (8, .ok 8) := by rfl

#print axioms updated_fresh
#print axioms updated_failed
#print axioms updated_read_throws
#print axioms transformed_setter
-- The second store is observable even when both arguments refer to the
-- same JS object. This is an observation model, not a Rust aliasing rule.
def transfer (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat) (reset : A) (s : S) :=
  match copyField read write dst src s with
  | (next, .ok ()) => write src reset next
  | (next, .error e) => (next, .error e)

theorem transfer_failed_read (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat) (reset : A)
    (s t : S) (e : E) (failed : read src s = (t, .error e)) :
    transfer read write dst src reset s = (t, .error e) := by
  simp [transfer, source_failed read write dst src s t e failed]

theorem transfer_failed_first (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat) (reset v : A)
    (s t u : S) (e : E) (got : read src s = (t, .ok v))
    (failed : write dst v t = (u, .error e)) :
    transfer read write dst src reset s = (u, .error e) := by
  simp [transfer, copyField, modify, got, failed]

theorem transfer_second (read : Nat → S → S × Except E A)
    (write : Nat → A → S → S × Except E Unit) (dst src : Nat) (reset v : A)
    (s t u : S) (got : read src s = (t, .ok v)) (stored : write dst v t = (u, .ok ())) :
    transfer read write dst src reset s = write src reset u := by
  simp [transfer, copyField, modify, got, stored]

theorem transfer_alias_trace :
    transfer (E := Unit) (fun _ (s : List Nat) => (s, .ok 23))
      (fun _ n s => (s ++ [n], .ok ())) 3 3 7 [] = ([23, 7], .ok ()) := by rfl

#print axioms transfer_failed_read
#print axioms transfer_failed_first
#print axioms transfer_second
#print axioms transfer_alias_trace
-- Projection starts with the state *after* the guard. Child handles
-- come from the live get operation, including its possible exception.
def resolvePath (get : Nat → Nat → S → S × Except E Nat) :
    List Nat → Nat → S → S × Except E Nat
  | [], r, s => (s, .ok r)
  | i :: rest, r, s =>
    match get r i s with
    | (t, .error e) => (t, .error e)
    | (t, .ok child) => resolvePath get rest child t

def storePath (get : Nat → Nat → S → S × Except E Nat)
    (put : Nat → A → S → S × Except E Unit) (v : A) :
    List Nat → Nat → S → S × Except E Unit
  | [], r, s => put r v s
  | i :: rest, r, s =>
    match get r i s with
    | (t, .error e) => (t, .error e)
    | (t, .ok child) => storePath get put v rest child t

theorem storePath_resolves (get : Nat → Nat → S → S × Except E Nat)
    (put : Nat → A → S → S × Except E Unit) (v : A) (path : List Nat) (r : Nat) (s : S) :
    storePath get put v path r s =
      match resolvePath get path r s with
      | (t, .error e) => (t, .error e)
      | (t, .ok target) => put target v t := by
  induction path generalizing r s with
  | nil => rfl
  | cons i rest ih =>
    rcases h : get r i s with ⟨t, child⟩
    cases child <;> simp [storePath, resolvePath, h, ih]

theorem fresh_target :
    storePath (E := Unit) (fun _ _ (s : Nat) => (s+1, .ok s))
      (fun target v _ => (target + v, .ok ())) 9 [0,1] 0 5 = (15, .ok ()) := by rfl

#print axioms storePath_resolves
#print axioms fresh_target
-- On this content-only path the checked standard String destructor
-- and local cleanup have no observable effects. In particular neither
-- operation authorizes a second getter on the caller's object.
def replaceText (guard : S → S × Except E Unit)
    (put : String → S → S × Except E Unit) (value : String) (s : S) : S × Except E Unit :=
  match guard s with
  | (t, .error e) => (t, .error e)
  | (t, .ok ()) => put value t

theorem text_guard_failed (guard : S → S × Except E Unit)
    (put : String → S → S × Except E Unit) (value : String) (s t : S) (e : E)
    (h : guard s = (t, .error e)) :
    replaceText guard put value s = (t, .error e) := by
  simp [replaceText, h]

theorem text_setter_throws (guard : S → S × Except E Unit)
    (put : String → S → S × Except E Unit) (value : String) (s t u : S) (e : E)
    (h : guard s = (t, .ok ())) (threw : put value t = (u, .error e)) :
    replaceText guard put value s = (u, .error e) := by
  simp [replaceText, h, threw]

theorem text_store_trace :
    replaceText (E := Unit) (fun n : Nat => (n+1, .ok ()))
      (fun _ n => (n+1, .error ())) "é" 0 = (2, .error ()) := by rfl

#print axioms text_guard_failed
#print axioms text_setter_throws
#print axioms text_store_trace
end LiveScalarFields
