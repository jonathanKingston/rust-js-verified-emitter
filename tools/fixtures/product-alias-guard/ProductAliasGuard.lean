-- Handwritten Lean/metadata-pair controls; not Rust extraction evidence.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std
set_option Aeneas.customDoElab false
namespace ProductAliasGuard
abbrev GoodUnit := Unit
abbrev BadWord := U32
abbrev BadFlag := Bool
abbrev BadProduct := U32 × Bool
abbrev OrdinaryProduct := U32 × Bool

def good_unit (_n : U32) : Result GoodUnit := .ok ()
def bad_word (value : BadWord) : Result U32 := .ok value
def bad_flag (value : BadFlag) : Result Bool := .ok value
def private_product (value : BadProduct) : Result U32 := .ok value.1
def bad_product (value : U32) (flag : Bool) : Result U32 :=
  private_product (value, flag)
def ordinary_private (value : OrdinaryProduct) : Result U32 := .ok value.1
def ordinary_product (value : U32) (flag : Bool) : Result U32 :=
  ordinary_private (value, flag)
end ProductAliasGuard

-- Durable module completion only; not exported as a compiler source root.
namespace ProductAliasGuard
theorem fixture_ready : True := by trivial
#print axioms fixture_ready
end ProductAliasGuard
