import JsCoreParse

/- A focused environment observation for the optional semantic mutants.
The ordinary expression evaluator deliberately leaves an unknown name stuck.
Instead, inspect the live locals after executing exactly the same statements
as Node. Refuse every fault, non-normal exit or missing outer write. -/
open JsCore

def main (args : List String) : IO Unit := do
  let [body] := args | throw (IO.userError "missing scope probe body")
  let some [(_, m)] := Parse.parseProgram [("scope", "function probe() {" ++ body ++ "}")]
    | throw (IO.userError "scope probe did not parse")
  let [fn] := m.functions | throw (IO.userError "expected a single function")
  let .ok (.next, locals, []) := execList 100 [("scope", m)] "scope" [] [] fn.body
    | throw (IO.userError "scope probe did not complete normally")
  let .ok (.num 7) := lookup locals "outer"
    | throw (IO.userError "outer write was lost")
  match locals.find? (·.name == "$inner") with
  | none => IO.println "undefined"
  | some b => IO.println (typeName b.value)
