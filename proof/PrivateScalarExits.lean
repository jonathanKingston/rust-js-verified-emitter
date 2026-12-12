import Std

/-! Closed scalar branches in a private storage frame. This models the
definite-initialization join separately from the emitted code. It assumes
that the source checker has excluded escaping loans and unmodeled effects. -/
namespace PrivateScalarExits

inductive Exit (α : Type) where
  | next (state : α)
  | returned (value : Nat)
  | panic
deriving DecidableEq

def continueWith {α : Type} (exit : Exit α) (k : α → Exit α) : Exit α :=
  match exit with
  | .next s => k s
  | .returned value => .returned value
  | .panic => .panic

-- No state is forwarded from an early return or a panicking arm.
def common (paths : List (Exit (List Nat))) (localId : Nat) : Prop :=
  ∀ live, Exit.next live ∈ paths → localId ∈ live

theorem intersect_next (paths : List (Exit (List Nat))) (live : List Nat) (i : Nat) :
    common (.next live :: paths) i ↔ i ∈ live ∧ common paths i := by
  unfold common
  simp only [List.mem_cons, Exit.next.injEq]
  constructor
  · intro h
    exact ⟨h live (.inl rfl), fun xs hx => h xs (.inr hx)⟩
  · rintro ⟨hi, h⟩ xs (rfl | hx)
    · exact hi
    · exact h xs hx

theorem omit_noncontinuing (paths : List (Exit (List Nat))) (v i : Nat) :
    common (.returned v :: .panic :: paths) i ↔ common paths i := by
  simp [common]

-- One effectful subject evaluation precedes the case split. The successful
-- arm sees the updated state. A terminal arm never evaluates the join.
def run (subject : Exit (Nat × Nat)) (arm : Nat → Exit Nat)
    (join : Nat → Nat → Exit Nat) : Exit Nat :=
  match subject with
  | .next (tag, state) => continueWith (arm tag) (join state)
  | .returned v => .returned v
  | .panic => .panic

theorem failure_order (arm : Nat → Exit Nat) (join : Nat → Nat → Exit Nat) :
    run .panic arm join = .panic := rfl

theorem returns_before_join (t s v : Nat) (arm : Nat → Exit Nat)
    (join : Nat → Nat → Exit Nat) (h : arm t = .returned v) :
    run (.next (t,s)) arm join = .returned v := by
  simp [run,h,continueWith]

theorem single_write (t s delta v : Nat) (arm : Nat → Exit Nat)
    (join : Nat → Nat → Exit Nat) (h : arm t = .next v) :
    run (.next (t,s+delta)) arm join = join (s+delta) v := by
  simp [run,h,continueWith]

#print axioms intersect_next
#print axioms omit_noncontinuing
#print axioms failure_order
#print axioms returns_before_join
#print axioms single_write
end PrivateScalarExits
