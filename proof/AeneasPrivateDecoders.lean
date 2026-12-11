import AeneasScalar

namespace AeneasPrivateDecoders
open Aeneas.Std AeneasScalar

def decodeVector {α : Type} (element : VectorElement) (decode : Value → Option α) :
    Value → Option (alloc.vec.Vec α)
  | .vector actual values =>
    if actual = element then do
      let decoded ← values.mapM decode
      if fits : decoded.length ≤ Usize.max then
        some (alloc.vec.Vec.from decoded fits)
      else none
    else none
  | _ => none

private theorem decodeItems_roundtrip {α : Type} (encode : α → Value) (decode : Value → Option α)
    (roundtrip : ∀ item, decode (encode item) = some item) (items : List α) :
    (items.map encode).mapM decode = some items := by
  induction items with
  | nil => rfl
  | cons item tail ih =>
    simp [List.mapM_cons, roundtrip, ih]

private theorem decodeItems_sound {α : Type} (encode : α → Value) (decode : Value → Option α)
    (sound : ∀ value item, decode value = some item → encode item = value)
    (values : List Value) (items : List α) (decoded : values.mapM decode = some items) :
    items.map encode = values := by
  induction values generalizing items with
  | nil =>
    simp at decoded
    subst items
    rfl
  | cons value tail ih =>
    rw [List.mapM_cons] at decoded
    cases current : decode value with
    | none => simp [current] at decoded
    | some item =>
      cases rest : tail.mapM decode with
      | none => simp [current, rest] at decoded
      | some items' =>
        simp [current, rest] at decoded
        subst items
        simp [sound value item current, ih items' rest]

theorem decodeVector_roundtrip {α : Type} (element : VectorElement)
    (encode : α → Value) (decode : Value → Option α)
    (roundtrip : ∀ item, decode (encode item) = some item) (vec : alloc.vec.Vec α) :
    decodeVector element decode (encodeVector element encode vec) = some vec := by
  simp only [encodeVector, decodeVector, ↓reduceIte, decodeItems_roundtrip encode decode roundtrip]
  have fits := vec.slice.property
  obtain ⟨slice⟩ := vec
  simp [alloc.vec.Vec.val, alloc.vec.Vec.from, fits, Slice.val_from]

theorem decodeVector_sound {α : Type} (element : VectorElement)
    (encode : α → Value) (decode : Value → Option α)
    (sound : ∀ value item, decode value = some item → encode item = value)
    (value : Value) (vec : alloc.vec.Vec α) (decoded : decodeVector element decode value = some vec) :
    encodeVector element encode vec = value := by
  cases value <;> try contradiction
  case vector actual values =>
    by_cases tag : actual = element
    · subst actual
      cases items : values.mapM decode with
      | none => simp [decodeVector, items] at decoded
      | some items' =>
        by_cases fits : items'.length ≤ Usize.max
        · simp [decodeVector, items, fits] at decoded
          subst vec
          simp [encodeVector, alloc.vec.Vec.from_val, decodeItems_sound encode decode sound values items' items]
        · simp [decodeVector, items, fits] at decoded
    · simp [decodeVector, tag] at decoded

theorem decodeVector_refuses_width {α : Type} (element : VectorElement) (decode : Value → Option α)
    (values : List Value) (items : List α) (decoded : values.mapM decode = some items)
    (overwide : Usize.max < items.length) :
    decodeVector element decode (.vector element values) = none := by
  simp [decodeVector, decoded, Nat.not_le_of_gt overwide]

#print axioms decodeVector_refuses_width
#print axioms decodeVector_roundtrip
#print axioms decodeVector_sound
end AeneasPrivateDecoders
