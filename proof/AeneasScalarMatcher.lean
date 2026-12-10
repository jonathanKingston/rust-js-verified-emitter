import AeneasScalar
import Lean
/- Untrusted fixed-width matcher admission helpers. No Core/JS semantics or
source preservation theorem is introduced here. -/
namespace AeneasScalarMatcher
open Lean Lean.Meta AeneasScalar
private def naturalLiteral (e : Expr) : MetaM Nat := do
  let e := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let .lit (.natVal n) := e | throwError "expected natural literal"
  return n
-- Literal patterns are inspected before any BitVec reduction: an out-of-range
-- tag must refuse rather than silently wrap to another byte/discriminant.
def patternLiteral (ty : Scalar) (e : Expr) : MetaM ScalarExpr := do
  let (kind, width, label) ← match ty with
    | .u8 => pure (``Aeneas.Std.UScalarTy.U8, 8, "u8")
    | .u32 => pure (``Aeneas.Std.UScalarTy.U32, 32, "u32")
    | _ => throwError "unsupported scalar literal pattern type"
  unless e.isAppOfArity ``Aeneas.Std.UScalar.mk 2 && e.getAppArgs[0]! == mkConst kind do
    throwError "expected {label} literal pattern"
  let bv := e.getAppArgs[1]!
  unless bv.isAppOfArity ``BitVec.ofNat 2 do throwError "expected bitvector literal pattern"
  unless (← naturalLiteral bv.getAppArgs[0]!) == width do throwError "expected {width}-bit pattern"
  let n ← naturalLiteral bv.getAppArgs[1]!
  match ty with
  | .u8 =>
    if h : n < 256 then return .byteLiteral ⟨n,h⟩ else throwError "u8 pattern out of range"
  | .u32 =>
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 pattern out of range"
  | _ => throwError "unsupported scalar literal pattern type"

def requireSubject (actual expected : Scalar) : MetaM Unit := do
  match actual, expected with
  | .u8, .u8 | .u32, .u32 => pure ()
  | _, _ => throwError "scalar matcher subject type mismatch"
def requireShape (params discriminants remaining alternatives : Nat) (inLoop : Bool) : MetaM Unit := do
  unless params == 0 && discriminants == 1 && remaining == 0 && alternatives > 0 do
    if inLoop then throwError "unsupported loop matcher shape"
    else throwError "unsupported scalar matcher shape"
end AeneasScalarMatcher

namespace AeneasScalar
open Aeneas Aeneas.Std
-- Nondependent wrapper elimination only; every source theorem is still checked.
@[simp] theorem u8_cases {α : Sort u} (value : U8) (f : BitVec 8 → α) :
    @UScalar.casesOn .U8 (fun _ => α) value f = f value.bv := by cases value; rfl
end AeneasScalar
#print axioms AeneasScalar.u8_cases
