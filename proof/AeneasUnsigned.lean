import AeneasScalar
import AeneasEncoding

/- Fixed-width functional model laws only. Source/byte certificates are generated
and checked separately; Rust decoder, Core/TypeFact and native JS bridges remain open. -/
namespace AeneasScalar
open Aeneas Aeneas.Std

theorem byte_codec_roundtrip (value : U8) : (match Value.byte value with | .byte n => some n | _ => none) = some value := rfl
theorem byte_codec_injective (left right : U8) (equal : Value.byte left = Value.byte right) : left = right := by cases equal; rfl
theorem byte_u32_disjoint (byte : U8) (word : U32) : Value.byte byte ≠ Value.uint word := by intro impossible; cases impossible
theorem byte_literal_exact (params locals : List Value) (value : Fin 256) :
    evalExpr params locals (.byteLiteral value) = some (.byte (U8.ofNatCore value.val value.isLt)) := by simp [evalExpr]
theorem byte_cast_to_u32 (params locals : List Value) (value : U8) (operand : ScalarExpr)
    (evaluated : evalExpr params locals operand = some (.byte value)) :
    evalExpr params locals (.cast .u32 operand) = some (.uint (UScalar.cast .U32 value)) := by simp [evalExpr,castValue,evaluated]
theorem word_cast_to_u8 (params locals : List Value) (value : U32) (operand : ScalarExpr)
    (evaluated : evalExpr params locals operand = some (.uint value)) :
    evalExpr params locals (.cast .u8 operand) = some (.byte (UScalar.cast .U8 value)) := by simp [evalExpr,castValue,evaluated]
theorem byte_widen_value_preserved (value : U8) : (UScalar.cast .U32 value).val = value.val := U8.cast_U32_val_eq value
theorem byte_equality (left right : U8) : equalValues (.byte left) (.byte right) = some (left == right) := rfl
theorem mixed_width_equality_refuses (byte : U8) (word : U32) : equalValues (.byte byte) (.uint word) = none := rfl
theorem byte_checked_arithmetic_is_not_admitted (params locals : List Value) (left right : ScalarExpr) (a b : U8)
    (ha : evalExpr params locals left = some (.byte a)) (hb : evalExpr params locals right = some (.byte b)) :
    evalWith params locals (.add left right) = .fail .undef := by simp [evalWith,ha,hb]
end AeneasScalar
#print axioms AeneasScalar.byte_codec_roundtrip
#print axioms AeneasScalar.byte_codec_injective
#print axioms AeneasScalar.byte_u32_disjoint
#print axioms AeneasScalar.byte_literal_exact
#print axioms AeneasScalar.byte_cast_to_u32
#print axioms AeneasScalar.word_cast_to_u8
#print axioms AeneasScalar.byte_widen_value_preserved
#print axioms AeneasScalar.byte_equality
#print axioms AeneasScalar.mixed_width_equality_refuses
#print axioms AeneasScalar.byte_checked_arithmetic_is_not_admitted
