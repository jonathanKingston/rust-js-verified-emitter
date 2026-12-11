import Std

/- The private representation is an abstract sum of undefined and a record.
   This model does not embed JS, the actual Core validator, or host JSON. -/
namespace CoreOptionalRecord

def encode : Option α → Sum Unit α
  | none => .inl ()
  | some value => .inr value

def arguments (value : Option α) (noneArgs someArgs : List β) : List (Sum α β) :=
  match value with
  | none => noneArgs.map Sum.inr
  | some payload => Sum.inl payload :: someArgs.map Sum.inr

def dispatch (value : Sum Unit α) (noneTarget someTarget : Nat)
    (noneArgs someArgs : List β) : Nat × List (Sum α β) :=
  match value with
  | .inl _ => (noneTarget, noneArgs.map Sum.inr)
  | .inr payload => (someTarget, Sum.inl payload :: someArgs.map Sum.inr)

theorem representations_disjoint (value : α) :
    encode (some value) ≠ encode (none : Option α) := by
  intro equal
  cases equal

theorem dispatch_preserves_tag_and_argument_order (value : Option α)
    (noneTarget someTarget : Nat) (noneArgs someArgs : List β) :
    dispatch (encode value) noneTarget someTarget noneArgs someArgs =
      (if value.isSome then someTarget else noneTarget, arguments value noneArgs someArgs) := by
  cases value <;> rfl

/- The graph must identify the scoped binder and its distinct source owner.
   This model checks the edge effects and the definite meet. It does not
   establish the source metadata, generated cleanup, or CFG refinement. -/
def someEdge (owner payload : Nat) (previous : Nat → Bool) (slot : Nat) : Bool :=
  if slot = payload then true else if slot = owner then false else previous slot

theorem some_initializes_only_the_fresh_payload (owner payload : Nat)
    (previous : Nat → Bool) : someEdge owner payload previous payload = true := by
  simp [someEdge]

theorem some_retires_owner (owner payload : Nat) (distinct : owner ≠ payload)
    (previous : Nat → Bool) : someEdge owner payload previous owner = false := by
  simp [someEdge, distinct]

theorem some_preserves_ordinary_slot (owner payload slot : Nat)
    (differentPayload : slot ≠ payload) (differentOwner : slot ≠ owner) (previous : Nat → Bool) :
    someEdge owner payload previous slot = previous slot := by
  simp [someEdge, differentPayload, differentOwner]

theorem some_none_join_does_not_initialize_owner_or_payload (owner payload : Nat)
    (distinct : owner ≠ payload) (noneState someState : Nat → Bool)
    (fresh : noneState payload = false) :
    (someEdge owner payload someState owner && noneState owner) = false ∧
      (someEdge owner payload someState payload && noneState payload) = false := by
  simp [someEdge, distinct, fresh]


/- A direct owned assignment has the same slot update as a Some edge. The
   actual source selection, emitted environment and CFG refinement are separate. -/
def directMove (source destination : Nat) (state : Nat → Bool) : Option (Nat → Bool) :=
  if state source && !state destination then some (someEdge source destination state) else none

theorem move_initializes_destination_and_retires_source (source destination : Nat)
    (state : Nat → Bool) (live : state source = true) (vacant : state destination = false)
    (distinct : source ≠ destination) :
    directMove source destination state = some (someEdge source destination state) ∧
    someEdge source destination state destination = true ∧
    someEdge source destination state source = false := by
  simp [directMove, live, vacant, someEdge, distinct]

theorem live_path_refuses_move (source destination : Nat)
    (left right : Nat → Bool) (live : left destination = true) :
    directMove source destination (fun slot => left slot || right slot) = none := by
  simp [directMove, live]

end CoreOptionalRecord
#print axioms CoreOptionalRecord.representations_disjoint
#print axioms CoreOptionalRecord.dispatch_preserves_tag_and_argument_order
#print axioms CoreOptionalRecord.some_initializes_only_the_fresh_payload
#print axioms CoreOptionalRecord.some_retires_owner
#print axioms CoreOptionalRecord.some_preserves_ordinary_slot
#print axioms CoreOptionalRecord.some_none_join_does_not_initialize_owner_or_payload
#print axioms CoreOptionalRecord.move_initializes_destination_and_retires_source
#print axioms CoreOptionalRecord.live_path_refuses_move
