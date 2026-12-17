import Add32

namespace Vetch.SourceAdd32
open Aeneas.Std

/-- This proof elaborates against an unchanged, genuinely generated Add32 module.
State the equality in Aeneas's Result rather than opening its coinductive representation. -/
theorem source_add (a b : Float32.Model) :
    F32Add.add32 a b = .ok (Float32.Model.add a b) := rfl

#print axioms F32Add.add32
#print axioms source_add
end Vetch.SourceAdd32
