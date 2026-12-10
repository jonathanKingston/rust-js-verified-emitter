import AeneasScalar
set_option Aeneas.customDoElab false
namespace AeneasScalar
open Aeneas Aeneas.Std

abbrev CallResolver := String → List Value → Result Value

def evalArguments (params locals : List Value) : List ScalarExpr → Option (List Value)
  | [] => some []
  | value :: rest => do return (← evalExpr params locals value) :: (← evalArguments params locals rest)

-- A compositional body semantics. Calls resolve to the actual source functions
-- in generated certificates; this is not a recursive Core evaluator or a proof
-- of compiler preservation/termination.
def evalCalls (calls : CallResolver) (params locals : List Value) : Tree → Result Value
  | .ret a => match evalExpr params locals a with | some v => .ok v | none => .fail .undef
  | .add a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x + y) | _, _ => .fail .undef
  | .sub a b => match evalExpr params locals a, evalExpr params locals b with
      | some (.uint x), some (.uint y) => do return .uint (← x - y) | _, _ => .fail .undef
  | .branch c yes no => match evalCondition params locals c with
      | some b => if b then evalCalls calls params locals yes else evalCalls calls params locals no
      | none => .fail .undef
  | .bind _ value body => do
      let value ← evalCalls calls params locals value
      evalCalls calls params (locals ++ [value]) body
  | .panic => .fail .panic
  | .assertFail => .fail .assertionFailure
  | .call callee arguments => match evalArguments params locals arguments with
      | some values => calls callee values
      | none => .fail .undef

def declarationJSON (entry : String × List Scalar × Scalar × Tree) : String :=
  let (callee, params, result, body) := entry
  "{\"name\":\"" ++ callee ++ "\",\"parameters\":[" ++
  String.intercalate "," (params.map encodeScalar) ++ "],\"result\":" ++ encodeScalar result ++ ",\"body\":" ++ encode body ++ "}"
def documentMany (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  "{\"version\":1,\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"

-- Layout labels are restricted ASCII source metadata in the untrusted exporter.
def documentWithRecords (records : List (String × List (String × Scalar)))
    (entries : List (String × List Scalar × Scalar × Tree)) : String :=
  if records.isEmpty then documentMany entries else
  let layouts := records.map (fun (recordName,fields) => "{\"name\":\"" ++ recordName ++ "\",\"fields\":[" ++
    String.intercalate "," (fields.map (fun (label,ty) => "{\"name\":\"" ++ label ++ "\",\"ty\":" ++ encodeScalar ty ++ "}")) ++ "]}")
  "{\"version\":1,\"records\":[" ++ String.intercalate "," layouts ++ "],\"functions\":[" ++ String.intercalate "," (entries.map declarationJSON) ++ "]}"

theorem call_reads_saved_arguments (calls : CallResolver) (params locals : List Value)
    (callee : String) (arguments : List ScalarExpr) (values : List Value)
    (read : evalArguments params locals arguments = some values) :
    evalCalls calls params locals (.call callee arguments) = calls callee values := by simp [evalCalls, read]
theorem call_failure_skips_continuation (calls : CallResolver) (params locals : List Value)
    (callee : String) (arguments : List ScalarExpr) (values : List Value)
    (read : evalArguments params locals arguments = some values)
    (failed : calls callee values = .fail error) (ty : Scalar) (body : Tree) :
    evalCalls calls params locals (.bind ty (.call callee arguments) body) = .fail error := by
  simp [evalCalls, read, failed, bind_tc_eq]
end AeneasScalar
#print axioms AeneasScalar.call_reads_saved_arguments
#print axioms AeneasScalar.call_failure_skips_continuation
