import CoreCalls

/- Initial source-ID linking model. The finite ID map's inverse law is an
explicit obligation: this file does not prove the Rust discovery algorithm,
LLBC decoding, Core typing or source-to-Core semantic preservation. -/
namespace ScalarCallLinking
open CoreCalls

-- A closed map must resolve every admitted source identity back to itself.
structure IdMap (n : Nat) where
  encode : Nat → Option (Fin n)
  decode : Fin n → Nat
  resolves : ∀ source index, encode source = some index → decode index = source

theorem source_identity_is_unambiguous (mapping : IdMap n)
    (left right : Nat) (index : Fin n)
    (hl : mapping.encode left = some index)
    (hr : mapping.encode right = some index) : left = right := by
  exact (mapping.resolves left index hl).symm.trans (mapping.resolves right index hr)

-- Once name/ID correspondence and signature preservation are established,
-- selecting a linked body preserves all outcomes, including the original trap.
def linked (source : Nat → Args parameters → Outcome (Denote result))
    (mapping : IdMap n) (index : Fin n) := source (mapping.decode index)

theorem linked_call_preserves_outcome
    (source : Nat → Args parameters → Outcome (Denote result))
    (mapping : IdMap n) (identity : Nat) (index : Fin n)
    (resolved : mapping.encode identity = some index) (arguments : Args parameters) :
    linked source mapping index arguments = source identity arguments := by
  simp only [linked, mapping.resolves identity index resolved]

-- Private dependencies are appended after selected roots; root positions remain
-- unchanged in the abstract list, even when a dependency calls another root.
theorem appended_dependencies_preserve_root_index (roots dependencies : List α)
    (index : Nat) (in_roots : index < roots.length) :
    (roots ++ dependencies)[index]? = roots[index]? := by
  simp [List.getElem?_append, in_roots]

#print axioms source_identity_is_unambiguous
#print axioms linked_call_preserves_outcome
#print axioms appended_dependencies_preserve_root_index
end ScalarCallLinking
