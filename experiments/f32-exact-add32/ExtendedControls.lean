import Add32Fragment
open Vetch.Add32Fragment
def controls : IO Unit := do
  for bad in [include_str "operand.mjs", include_str "reference.mjs", include_str "shadow.mjs"] do
    unless (check bad).isNone do throw (IO.userError "strict checker accepted a changed operand, reference or shadow")
  IO.println "strict checker refuses operand, reference and module-local shadow mutations"
#eval controls
