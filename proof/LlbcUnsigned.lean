import CoreUnsignedValues

/- Initial abstract LLBC unsigned admission model. Does not prove the serde
   decoder, Rust adapter/TypeFacts, native arithmetic/conversion, Oxc printing,
   or Charon-to-Rust semantics. Tests supply separate source execution evidence. -/
namespace LlbcUnsigned
inductive Profile where
  | bits32 | bits64
  deriving DecidableEq, Repr
inductive Width where
  | u8 | u32 | usize
  deriving DecidableEq, Repr

def targetProfile : Nat → Option Profile
  | 4 => some .bits32
  | 8 => some .bits64
  | _ => none

theorem accepted_target_bytes {bytes : Nat} {profile : Profile}
    (h : targetProfile bytes = some profile) : bytes = 4 ∨ bytes = 8 := by
  unfold targetProfile at h
  split at h <;> simp_all

theorem target32 : targetProfile 4 = some .bits32 := rfl
theorem target64 : targetProfile 8 = some .bits64 := rfl

def bound (profile : Profile) : Width → Nat
  | .u8 => 256
  | .u32 => 4294967296
  | .usize => match profile with
    | .bits32 => 4294967296
    | .bits64 => 18446744073709551616

theorem positive_bound (profile : Profile) (width : Width) : 0 < bound profile width := by
  cases profile <;> cases width <;> decide

def admit (profile : Profile) (declared tag : Width) (value : Nat) : Bool :=
  decide (declared = tag ∧ value < bound profile declared)

theorem literal_type_and_range {profile : Profile} {declared tag : Width} {value : Nat}
    (h : admit profile declared tag value = true) :
    declared = tag ∧ value < bound profile declared := by
  simpa [admit] using h

def lowerLiteral (width : Width) (value : Nat) := (width, value)
theorem literal_value_preserved (width : Width) (value : Nat) :
    (lowerLiteral width value).2 = value := rfl

def sourceCast (profile : Profile) (target : Width) (value : Nat) :=
  value % bound profile target

theorem cast_agrees_core (profile : Profile) (target : Width) (value : Nat) :
    sourceCast profile target value = CoreScalar.cast (bound profile target) value := rfl

theorem cast_range (profile : Profile) (target : Width) (value : Nat) :
    sourceCast profile target value < bound profile target :=
  CoreScalar.cast_preserves_range (positive_bound profile target)

theorem widening_value_preserved {profile : Profile} {source target : Width} {value : Nat}
    (range : value < bound profile source) (widths : bound profile source ≤ bound profile target) :
    sourceCast profile target value = value :=
  CoreScalar.widening_identity range widths

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def sourceCompare : Comparison → Nat → Nat → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/- Equality of admitted values agrees with equality of their canonical
   representations; this excludes signed zero exactly as CoreUnsignedValues does. -/
theorem equality_canonical (a b : Nat) :
    sourceCompare .eq a b = true ↔ CoreUnsignedValues.encode a = CoreUnsignedValues.encode b := by
  simp [sourceCompare, CoreUnsignedValues.strict_equality_iff]

theorem ordered_duality (a b : Nat) :
    sourceCompare .le a b = sourceCompare .ge b a := rfl


#print axioms accepted_target_bytes
#print axioms target32
#print axioms target64
#print axioms positive_bound
#print axioms literal_type_and_range
#print axioms literal_value_preserved
#print axioms cast_agrees_core
#print axioms cast_range
#print axioms widening_value_preserved
#print axioms equality_canonical
#print axioms ordered_duality
end LlbcUnsigned
