import CoreScalar

/- Mathematical model for canonical unsigned backend values. This is not a proof
   of Rust TypeFacts, native JavaScript arithmetic/conversion, Oxc printing, or a
   frontend bridge. Nat deliberately excludes JavaScript signed zero: SameValue
   preservation is covered separately by runtime tests. -/
namespace CoreUnsignedValues

def safeMaximum : Nat := 9007199254740991
def usizeModulus : Nat := 18446744073709551616

inductive Representation where
  | number (value : Nat)
  | bigint (value : Nat)
  deriving DecidableEq, Repr

def decode : Representation → Nat
  | .number n | .bigint n => n

def encode (value : Nat) : Representation :=
  if value ≤ safeMaximum then .number value else .bigint value

def Canonical : Representation → Prop
  | .number n => n ≤ safeMaximum
  | .bigint n => safeMaximum < n ∧ n < usizeModulus

theorem decode_encode (value : Nat) : decode (encode value) = value := by
  unfold encode
  split <;> rfl

theorem encode_injective {a b : Nat} (h : encode a = encode b) : a = b := by
  have := congrArg decode h
  simpa only [decode_encode] using this

theorem strict_equality_iff (a b : Nat) : encode a = encode b ↔ a = b :=
  ⟨encode_injective, congrArg encode⟩

theorem encoded_range {value : Nat} (h : value < usizeModulus) :
    Canonical (encode value) := by
  unfold encode
  split
  · exact ‹value ≤ safeMaximum›
  · exact ⟨Nat.lt_of_not_ge ‹¬value ≤ safeMaximum›, h⟩

theorem canonical_reencode {r : Representation} (h : Canonical r) :
    encode (decode r) = r := by
  cases r with
  | number n => simp only [Canonical] at h; simp [decode, encode, h]
  | bigint n =>
      simp only [Canonical] at h
      simp [decode, encode, Nat.not_le.mpr h.1]

theorem canonical_decode_injective {a b : Representation}
    (ha : Canonical a) (hb : Canonical b) (h : decode a = decode b) : a = b := by
  rw [← canonical_reencode ha, ← canonical_reencode hb, h]

theorem canonical_number_exact {n : Nat} (h : Canonical (.number n)) :
    n < 9007199254740992 := by
  change n ≤ 9007199254740991 at h
  omega

theorem bigint_bounds_before_small_conversion {n : Nat}
    (admitted : n < usizeModulus) (small : n ≤ safeMaximum) :
    n < usizeModulus ∧ Canonical (.number n) ∧ encode n = .number n := by
  exact ⟨admitted, small, by simp [encode, small]⟩

theorem narrowing_exact_number {bound value : Nat}
    (positive : 0 < bound) (small : bound ≤ 9007199254740992) :
    CoreScalar.cast bound value < bound ∧
    CoreScalar.cast bound value ≤ safeMaximum := by
  have range := CoreScalar.cast_preserves_range (value := value) positive
  constructor
  · exact range
  · unfold safeMaximum
    omega

theorem narrowing_u8 (value : Nat) :
    CoreScalar.cast 256 value < 256 ∧ Canonical (.number (CoreScalar.cast 256 value)) :=
  narrowing_exact_number (by decide) (by decide)

theorem narrowing_u32 (value : Nat) :
    CoreScalar.cast 4294967296 value < 4294967296 ∧
    Canonical (.number (CoreScalar.cast 4294967296 value)) :=
  narrowing_exact_number (by decide) (by decide)

theorem widening_representation_identity {small large value : Nat}
    (range : value < small) (widths : small ≤ large) :
    encode (CoreScalar.cast large value) = encode value := by
  rw [CoreScalar.widening_identity range widths]

#print axioms decode_encode
#print axioms encode_injective
#print axioms strict_equality_iff
#print axioms encoded_range
#print axioms canonical_reencode
#print axioms canonical_decode_injective
#print axioms canonical_number_exact
#print axioms bigint_bounds_before_small_conversion
#print axioms narrowing_exact_number
#print axioms narrowing_u8
#print axioms narrowing_u32
#print axioms widening_representation_identity
end CoreUnsignedValues
