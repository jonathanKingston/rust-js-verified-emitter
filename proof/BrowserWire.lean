namespace BrowserBoundary

inductive Wire where
  | unit
  | nat (value : Nat)
  | bool (value : Bool)
  | text (value : String)
  | null
  | array (items : List Wire)
  | object (fields : List (String × Wire))
  /-- A JavaScript function, such as an emitted Rust callback. -/
  | callable
  | other

abbrev U32 := Fin (2 ^ 32)

def decodeU32 : Wire → Option U32
  | .nat value => if h : value < 2 ^ 32 then some ⟨value, h⟩ else none
  | _ => none

def decodeBool : Wire → Option Bool
  | .bool value => some value
  | _ => none

def decodeText : Wire → Option String
  | .text value => some value
  | _ => none

def decodeArray (decodeItem : Wire → Option α) : Wire → Option (List α)
  | .array items => items.mapM decodeItem
  | _ => none

end BrowserBoundary
