import Lean
/- Executable admission for nominal names erased by the pinned Aeneas extraction.
This is not a proof of Charon/Aeneas extraction or the JSON decoder. -/
namespace AeneasNominal
open Lean
private def text (j : Json) (key : String) : Except String String := do
  (← j.getObjVal? key).getStr?
private def flag (j : Json) (key : String) : Except String Bool := do
  (← j.getObjVal? key).getBool?
private def array (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?
private def number (j : Json) (key : String) : Except String Nat := do
  (← j.getObjVal? key).getNat?
private def simpleName (s : String) : Bool :=
  s.splitOn "." |>.all (fun part => !part.isEmpty &&
    part.toList.all (fun c => decide (c.toNat < 128) && (c.isAlphanum || c == '_')) && !part.toList.head!.isDigit)
private partial def mentionsAdt (id : Nat) (j : Json) (fuel := 128) : Bool :=
  if fuel == 0 then true else
  let direct := ((j.getObjVal? "Adt").bind (number · "id")).toOption == some id
  direct || match j with
    | .arr values => values.any (fun v => mentionsAdt id v (fuel-1))
    | .obj values => values.toArray.any (fun (_,v) => mentionsAdt id v (fuel-1))
    | _ => false
private def hasTrait (id : Nat) (functions : Array Json) : Except String Bool := do
  for fn in functions do
    if fn == .null then continue
    let item ← fn.getObjVal? "item_meta"
    unless ← flag item "is_local" do continue
    let path ← array item "name"
    let glue := path.any (fun p => ((p.getObjVal? "Builtin").bind (·.getArrVal? 0) |>.bind Json.getStr?).toOption == some "DropGlue")
    if glue then continue
    if let .ok method := (← fn.getObjVal? "src").getObjVal? "TraitImpl" then
      let args ← (← method.getObjVal? "trait_ref").getObjVal? "generics"
      let types ← array args "types"
      let some self := types[0]? | throw "missing trait Self type"
      if mentionsAdt id self then return true
  return false

-- No suffix/name guessing: join Aeneas's emitted declaration ID/name table to
-- the original LLBC table, then admit only local nongeneric empty products.
def emptyNames (moduleText : String) (translation source : Json) : Except String (Array Name) := do
  unless (← text translation "aeneas_version") == "nightly-2026.12.06-7d2dc39" &&
      (← text translation "charon_version") == "0.1.336" &&
      (← text source "charon_version") == "0.1.336" do throw "nominal metadata version mismatch"
  let crate ← source.getObjVal? "translated"
  unless (← text crate "preset") == "Aeneas" && (← text translation "crate") == (← text crate "crate_name") do
    throw "nominal metadata crate/preset mismatch"
  let declarations ← array crate "type_decls"
  let functions ← array crate "fun_decls"
  let mut ids : Array Nat := #[]
  let mut declarationsById : Array (Nat × Json) := #[]
  for declaration in declarations do
    if declaration == .null then continue
    let id ← number declaration "def_id"
    if ids.contains id then throw "duplicate nominal source type ID"
    ids := ids.push id
    declarationsById := declarationsById.push (id,declaration)
  let mut seenIds : Array Nat := #[]
  let mut seenNames : Array String := #[]
  let mut result := #[]
  for entry in ← array translation "types" do
    let id ← number entry "def_id"
    let leanName ← text entry "lean_name"
    if seenIds.contains id || seenNames.contains leanName then throw "duplicate nominal metadata type"
    seenIds := seenIds.push id
    seenNames := seenNames.push leanName
    let some (_,declaration) := declarationsById.find? (fun pair => pair.1 == id)
      | throw "unknown nominal source type ID"
    let kind ← declaration.getObjVal? "kind"
    let .ok (.arr fields) := kind.getObjVal? "Struct" | continue
    unless fields.isEmpty do continue
    let item ← declaration.getObjVal? "item_meta"
    unless (← flag entry "is_local") && (← flag item "is_local") && !(← flag item "is_extern") do continue
    let generics ← (← declaration.getObjVal? "generics").getObj?
    unless generics.toArray.all (fun (_,v) => match v with | .arr vs => vs.isEmpty | _ => false) do continue
    if ← hasTrait id functions then continue
    unless simpleName leanName && (← text entry "lean_file") == moduleText.toName.getString! ++ ".lean" do
      throw "nominal metadata module/name mismatch"
    let mut rustPath := #[]
    for part in ← array item "name" do
      let ident ← (← part.getObjVal? "Ident").getArr?
      let some component := ident[0]? | throw "missing nominal Rust path component"
      rustPath := rustPath.push (← component.getStr?)
    unless (← text entry "rust_name") == String.intercalate "::" rustPath.toList do
      throw "nominal metadata Rust path mismatch"
    result := result.push leanName.toName
  return result

def load (moduleText translationFile sourceFile : String) : IO (Array Name) := do
  let translation ← IO.ofExcept (Json.parse (← IO.FS.readFile translationFile))
  let source ← IO.ofExcept (Json.parse (← IO.FS.readFile sourceFile))
  IO.ofExcept (emptyNames moduleText translation source)
end AeneasNominal
