/- Initial definite-initialization model for the LLBC slot-CFG pass. These
pointwise set laws justify the transfer/intersection design, not the Rust graph
builder, its fixed-point implementation or actual LLBC-to-Core translation. -/
namespace CoreInitialization
abbrev Init := Nat → Prop
def Subset (a b : Init) : Prop := ∀ id, a id → b id
def gen (state : Init) (slot : Nat) : Init := fun id => id = slot ∨ state id
def kill (state : Init) (slot : Nat) : Init := fun id => state id ∧ id ≠ slot
def meet (a b : Init) : Init := fun id => a id ∧ b id

theorem gen_monotone (h : Subset a b) : Subset (gen a slot) (gen b slot) := by
  intro id initialized
  rcases initialized with same | prior
  · exact Or.inl same
  · exact Or.inr (h id prior)

theorem kill_monotone (h : Subset a b) : Subset (kill a slot) (kill b slot) := by
  intro id initialized
  exact ⟨h id initialized.1, initialized.2⟩

theorem meet_left : Subset (meet a b) a := fun _ h => h.1
theorem meet_right : Subset (meet a b) b := fun _ h => h.2

theorem meet_greatest (left : Subset state a) (right : Subset state b) :
    Subset state (meet a b) := fun id h => ⟨left id h, right id h⟩

theorem storage_live_cannot_supply_old_value (state : Init) (slot : Nat) :
    ¬ kill state slot slot := by
  intro h
  exact h.2 rfl

theorem whole_assignment_initializes (state : Init) (slot : Nat) :
    gen state slot slot := Or.inl rfl

inductive Action where | assign : Nat → Action | storage : Nat → Action

def applyAction (state : Init) : Action → Init
  | .assign slot => gen state slot
  | .storage slot => kill state slot

def transfer (state : Init) : List Action → Init
  | [] => state
  | action :: rest => transfer (applyAction state action) rest

theorem transfer_monotone (actions : List Action) (h : Subset a b) :
    Subset (transfer a actions) (transfer b actions) := by
  induction actions generalizing a b with
  | nil => exact h
  | cons action rest ih =>
    apply ih
    cases action with
    | assign slot => exact gen_monotone h
    | storage slot => exact kill_monotone h

/- A validated edge demands exactly its target's initialized slot set. The
meet condition makes every predecessor able to supply those values; individual
operand reads/field updates still require separate validation in source order. -/
theorem join_requires_values_from_every_predecessor (required : Init) (outgoing : Nat → Init)
    (available : ∀ predecessor, Subset required (outgoing predecessor))
    (predecessor slot : Nat) (needed : required slot) :
    outgoing predecessor slot := available predecessor slot needed

#print axioms gen_monotone
#print axioms kill_monotone
#print axioms meet_left
#print axioms meet_right
#print axioms meet_greatest
#print axioms storage_live_cannot_supply_old_value
#print axioms whole_assignment_initializes
#print axioms transfer_monotone
#print axioms join_requires_values_from_every_predecessor
end CoreInitialization
