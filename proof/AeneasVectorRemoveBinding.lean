import Aeneas
import Lean

namespace AeneasVectorRemoveBinding
open Lean Meta Aeneas.Std

structure Call where
  row : Expr
  receiver : Expr
  index : Expr

private def expect (condition : Bool) (message : String) : MetaM Unit :=
  unless condition do throwError message

private def uses (expr : Expr) (constructor : Name) (arguments : Array Expr) : Bool :=
  expr.isAppOfArity constructor arguments.size && expr.getAppArgs == arguments

private def resultType (result row : Expr) : Bool := Id.run do
  let #[success] := result.getAppArgs | return false
  let #[entry, remaining] := success.getAppArgs | return false
  return result.isAppOfArity ``Result 1 && success.isAppOfArity ``Prod 2 &&
    entry == row && uses remaining ``alloc.vec.Vec #[row]

/-- Verify the shape of the opaque declaration chosen by the caller's pinned
    Rust/Charon identity witness. A Lean name or this shape alone is not
    standard-library provenance, and supplies no executable interpretation. -/
def checkDeclaration (foreign : Name) : MetaM Unit := do
  let .axiomInfo decl ← getConstInfo foreign
    | throwError "Vec::remove must remain the pinned opaque declaration"
  expect ((← getUnfoldEqnFor? foreign (nonRec := true)).isNone)
    "opaque Vec::remove unexpectedly has an equation"
  forallTelescope decl.type fun parameters result => do
    let #[row, allocator, receiver, index] := parameters
      | throwError "Vec::remove requires row, allocator, receiver and index binders"
    let binders ← parameters.mapM fun parameter => return (← parameter.fvarId!.getDecl).binderInfo
    expect (binders == #[.implicit, .default, .default, .default])
      "Vec::remove binder visibility differs from the pinned declaration"
    expect ((← inferType row).isSort && (← inferType allocator).isSort)
      "Vec::remove row and allocator parameters must be types"
    expect (uses (← inferType receiver) ``alloc.vec.Vec #[row])
      "Vec::remove receiver must be Vec of its original row, with allocator erased from Vec"
    expect ((← inferType index) == mkConst ``Usize)
      "Vec::remove requires the original full-width Usize"
    expect (resultType result row)
      "Vec::remove success must return the removed row and ordered Vec remainder"

/-- Check a single call against independently identified row, receiver and
    index operands. Only the exact Global allocator tag is erased. The index
    is returned as the original expression without conversion or range guess. -/
def checkCall (foreign : Name) (expected : Call) (expression : Expr) : MetaM Call := do
  checkDeclaration foreign
  let expression := expression.consumeMData
  expect (expression.isAppOfArity foreign 4) "expected exact Vec::remove application"
  let args := expression.getAppArgs
  expect (args[0]! == expected.row) "Vec::remove row type differs from the checked source"
  expect (args[1]! == mkConst ``alloc.alloc.Global) "Vec::remove requires the Global allocator"
  expect (args[2]! == expected.receiver) "Vec::remove receiver differs from the checked source"
  expect (args[3]! == expected.index) "Vec::remove index differs from the checked source"
  expect (← isDefEq (← inferType args[3]!) (mkConst ``Usize))
    "Vec::remove index must remain Usize"
  expect (resultType (← inferType expression) args[0]!)
    "Vec::remove application does not preserve the removed row and remainder types"
  return ⟨args[0]!, args[2]!, args[3]!⟩

end AeneasVectorRemoveBinding
