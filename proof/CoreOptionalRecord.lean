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

end CoreOptionalRecord
#print axioms CoreOptionalRecord.representations_disjoint
#print axioms CoreOptionalRecord.dispatch_preserves_tag_and_argument_order
