import JsCoreParse
import Lean.Data.Json

/- This IO driver is not trusted. For a unit compiled from Aeneas trees it
selects the exports whose Rust function takes `u32`, `bool` or byte-slice arguments, returns a
`u32` and whose tree uses only what `AeneasJsCoreRead.readT` reads, and
writes a certificate whose every claim is rechecked by Lean's kernel:

* the exact bytes of every module parse under `JsCore.Parse`;
* `readT` reads the tree the unit's artifact proves equal to the Rust function;
* the symbolic executor computes that reading from the export;
* the export agrees with the Rust function (`AeneasJsCoreRead` /
  `AeneasJsCoreCalls`, proved once for every tree), and refuses other inputs.

Exports outside that subset are listed, not certified. No proof in the
certificate is specific to the program.

usage: ValidateAeneasJsMain.lean NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json
         MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+ -/

open Lean

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

/-- Tags of the expressions `readE` reads. -/
partial def exprOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] | .arr #[.str "literal", _]
  | .arr #[.str "boolean", _] | .arr #[.str "byte_literal", _] => true
  | .arr #[.str "not", a] => exprOk a
  | .arr #[.str "cast", .str t, a] => (t == "usize" || t == "u32") && exprOk a
  | .arr #[.str "byte_slice_len", .arr #[.str "param", _]] => true
  | .arr #[.str t, a, b] =>
    ["less", "greater", "less_equal", "greater_equal", "equal", "different"].contains t &&
      exprOk a && exprOk b
  | _ => false

def condOk : Json → Bool := exprOk

/-- Tags of the trees `readT` reads. -/
partial def treeOk : Json → Bool
  | .arr #[.str "ret", a] => exprOk a
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] => exprOk a && exprOk b
  | .arr #[.str "branch", c, y, n] => condOk c && treeOk y && treeOk n
  | .arr #[.str "bind", _, .arr #[.str "ret", e], body] => exprOk e && treeOk body
  | .arr #[.str "bind", .str "u32", .arr #[.str op, a, b], body] =>
    (op == "add" || op == "sub") && exprOk a && exprOk b && treeOk body
  | .arr #[.str "bind", .str "u8", .arr #[.str "byte_slice_get", .arr #[.str "param", _], i], body] =>
    exprOk i && treeOk body
  | .arr #[.str "panic"] => true
  | _ => false

structure Param where
  ty : String     -- JsCore type
  lean : String   -- Lean binder type
  value : String  -- AeneasScalar value constructor
  input : String → String
  bytes : Bool := false

def param? : Json → Option Param
  | .str "u32" => some ⟨".u32", "U32", ".uint", fun p => s!".num {p}.val", false⟩
  | .str "bool" => some ⟨".bool", "Bool", ".boolean", fun p => s!".bool {p}", false⟩
  | .str "byte_slice" => some ⟨".bytes", "Slice U8", ".bytes", fun p => s!".bytes ({p}.val.map (·.val))", true⟩
  | _ => none

def certificateFor (art : String) (multi : Bool) (entry exported callee : String) (index : Nat)
    (params : List Param) : String :=
  let e := reprStr entry
  let x := reprStr exported
  let id := s!"e{index}_{exported}".map fun c => if c.isAlphanum then c else '_'
  let program := if multi then s!"{art}.program{index}" else s!"{art}.program"
  let source := if multi then s!"{art}.source_eq{index}" else s!"{art}.source_eq"
  let names := (List.range params.length).map (s!"p{·}")
  let binders := " ".intercalate ((params.zip names).map fun (p, n) => s!"({n} : {p.lean})") ++
    String.join ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"\n    (small_{n} : ({n}.val.length : Int) ≤ u32Max)" else none)
  let smalls := ", ".intercalate ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"small_{n}" else none)
  let args := ", ".intercalate ((params.zip names).map fun (p, n) => p.input n)
  let values := ", ".intercalate ((params.zip names).map fun (p, n) => s!"{p.value} {n}")
  let tys := ", ".intercalate (params.map (·.ty))
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  let good := s!"(by simp [AeneasJsCoreRead.Good{if smalls.isEmpty then "" else ", " ++ smalls}])"
  let agrees := if multi then
      s!"  AeneasJsCoreCalls.export_agrees_u32_read {id}_computes {id}_translates {art}.calls [{values}]\n" ++
      s!"    {good} rfl (" ++ source ++ " " ++ " ".intercalate names ++ ")\n\n"
    else
      s!"  AeneasJsCoreRead.export_agrees_u32 {id}_computes {id}_translates [{values}]\n" ++
      s!"    {good} rfl (" ++ source ++ " " ++ " ".intercalate names ++ ")\n\n"
  s!"/-- The reading of the tree Aeneas exported for `{callee}`. -/\n" ++
  s!"def {id}_tree : Tree := (AeneasJsCoreRead.readT [] 0 {program}).getD Tree.panic\n\n" ++
  s!"theorem {id}_translates : AeneasJsCoreRead.readT [] 0 {program} = some {id}_tree :=\n" ++
  "  eq_some_getD (by decide +kernel)\n\n" ++
  s!"/-- The export `{exported}` computes that reading. -/\n" ++
  s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
  "  decide +kernel\n\n" ++
  s!"/-- Calling `{exported}` returns what `{callee}` returns, and throws where it panics. -/\n" ++
  s!"theorem {id}_agrees {binders} :\n" ++
  s!"    (∀ n, {model} = .ok n →\n" ++
  s!"      ∃ fuel h, callExport fuel program {e} {x} [{args}] = .ok (.num n.val, h)) ∧\n" ++
  s!"    (∀ err, {model} = .fail err → err ≠ .undef → err ≠ .arrayOutOfBounds →\n" ++
  s!"      ∃ fuel, callExport fuel program {e} {x} [{args}] = .error .thrown) :=\n" ++
  agrees ++
  "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
  s!"theorem {id}_rejects (inputs : List Input)\n" ++
  s!"    (bad : allOk (allocateAll [] inputs).2 (pad {params.length} (allocateAll [] inputs).1) [{tys}] = false) :\n" ++
  s!"    ∃ fuel, callExport fuel program {e} {x} inputs = .error .thrown :=\n" ++
  s!"  rejects_of {id}_computes inputs bad\n\n"

def main (args : List String) : IO UInt32 := do
  let ns :: output :: artModule :: artFile :: unitFile :: manifestFile :: entry :: rest := args
    | throw (IO.userError "usage: ValidateAeneasJsMain.lean NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let artText ← IO.FS.readFile artFile
  let multi := (artText.splitOn "namespace AeneasCallsArtifact").length > 1
  let art := if multi then "AeneasCallsArtifact" else "AeneasScalarArtifact"
  let unit ← IO.ofExcept (Json.parse (← IO.FS.readFile unitFile))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestFile))
  let functions ← IO.ofExcept (unit.getObjValAs? (Array Json) "functions")
  let exports ← IO.ofExcept (manifest.getObjValAs? (Array Json) "exports")
  let mut texts : List (String × String × String) := []
  for (spec, file, incl) in modules do
    texts := texts ++ [(spec, ← IO.FS.readFile file, incl)]
  if (JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t))).isNone then
    IO.eprintln "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore."
    return 1
  let mut body := ""
  let mut certified : List String := []
  let mut skipped : List String := []
  let mut axioms : List String := []
  for ex in exports do
    let exported ← IO.ofExcept (ex.getObjValAs? String "name")
    let index ← IO.ofExcept (ex.getObjValAs? Nat "function")
    let some fn := functions[index]? | throw (IO.userError s!"export {exported} names a missing function")
    let callee ← IO.ofExcept (fn.getObjValAs? String "name")
    let ps ← IO.ofExcept (fn.getObjValAs? (Array Json) "parameters")
    let result ← IO.ofExcept (fn.getObjVal? "result")
    let tree ← IO.ofExcept (fn.getObjVal? "body")
    let params := ps.toList.filterMap param?
    if params.length != ps.size then
      skipped := skipped ++ [s!"{exported}: a parameter is not u32, bool or a byte slice"]
    else if result != .str "u32" then
      skipped := skipped ++ [s!"{exported}: the result is not u32"]
    else if !treeOk tree then
      skipped := skipped ++ [s!"{exported}: the tree uses something the reading does not cover yet"]
    else
      body := body ++ certificateFor art multi entry exported callee index params
      certified := certified ++ [exported]
      let id := s!"e{index}_{exported}".map fun c => if c.isAlphanum then c else '_'
      axioms := axioms ++ [s!"{id}_agrees", s!"{id}_rejects"]
  let mut sources := ""
  let mut keyed : List String := []
  let mut i := 0
  for (spec, text, incl) in texts do
    sources := sources ++
      s!"def javascript{i} : String := " ++ reprStr text ++ "\n\n" ++
      s!"def characters{i} : List Char := " ++ reprStr text.toList ++ "\n\n" ++
      s!"theorem characters_match{i} : String.ofList characters{i} = javascript{i} := by rfl\n\n" ++
      "-- Independently read the browser artifact during elaboration.\n" ++
      s!"theorem bytes_match{i} : javascript{i} = include_str {reprStr incl} := by rfl\n\n"
    keyed := keyed ++ [s!"({reprStr spec}, characters{i})"]
    i := i + 1
  let skippedText := String.join (skipped.map fun s => s!"-- Not certified: {s}\n")
  let certificate :=
    s!"import JsCoreParse\nimport AeneasJsCoreCalls\nimport {artModule}\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n\n" ++
    s!"namespace {ns}\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar JsCore.Sym AeneasJsCoreScalar\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    sources ++
    "def modules : List (String × List Char) := [" ++ ", ".intercalate keyed ++ "]\n\n" ++
    "/-- The program the shared JsCore parser reads from those bytes. -/\n" ++
    "def program : Program := (parseProgramChars modules).getD []\n\n" ++
    "theorem parses : parseProgramChars modules = some program :=\n" ++
    "  eq_some_getD (by decide +kernel)\n\n" ++
    skippedText ++ (if skipped.isEmpty then "" else "\n") ++
    body ++
    s!"end {ns}\n" ++ String.join (axioms.map fun t => s!"#print axioms {ns}.{t}\n")
  IO.FS.writeFile output certificate
  IO.println s!"Aeneas exports certified: {certified.length} ({", ".intercalate certified}); not certified: {skipped.length}."
  for s in skipped do IO.println s!"  not certified: {s}"
  return 0
