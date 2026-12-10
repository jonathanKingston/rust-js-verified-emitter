import Std

/- Pointwise shape of the outbound sequence codec. The actual builder, JS
   evaluator, and heap observations are separate from the List model. -/
namespace CoreOwnedReturn

def encode (element : α → β) (values : List α) : List β := values.map element

theorem encode_preserves_length (element : α → β) (values : List α) :
    (encode element values).length = values.length := by simp [encode]

theorem encode_preserves_order (element : α → β) (values : List α) (index : Nat)
    (inside : index < values.length) :
    (encode element values)[index]'(by simpa [encode] using inside) =
      element (values[index]'inside) := by simp [encode]

end CoreOwnedReturn
#print axioms CoreOwnedReturn.encode_preserves_length
#print axioms CoreOwnedReturn.encode_preserves_order
