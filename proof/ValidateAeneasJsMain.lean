import JsCoreParse
import Lean.Data.Json

/- This IO driver is not trusted. For a unit compiled from Aeneas trees it
selects the exports whose Rust function takes `u32`, `bool` or byte-slice
arguments, returns a `u32`, a `bool` or a record, and whose tree uses only what
`AeneasJsCoreCheck.chkT` reads (scalar arithmetic, conditions, byte reads,
records, loops and calls to loops), and writes a certificate whose every claim
is rechecked by Lean's kernel:

* the exact bytes of every module parse under `JsCore.Parse`;
* the symbolic executor reads a tree from the export (`_computes`);
* the checker relates that tree to the tree the unit's artifact proves equal
  to the Rust function (`_checks`);
* the export agrees with the Rust function (`AeneasJsCoreCheck.export_agrees`,
  proved once for every tree the checker accepts), and refuses other inputs.

Exports outside that subset are listed, not certified. No proof in the
certificate is specific to the program.

With `--lax`, JavaScript `+` may stand for any checked Rust addition, and the
certificate then claims nothing about overflow. Without it (the default), `+`
is accepted only where a comparison the code has just made bounds the left
operand below `u32::MAX` and the right one is `1`, so overflow is still claimed
to throw everywhere.

With `--direct-kernel` the closed execution and translation goals use the
same decidable proof term, without a second evaluation for diagnostics.

usage: ValidateAeneasJsMain.lean [--lax] [--direct-kernel] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json
         MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+ -/

open Lean

partial def triples : List String → Option (List (String × String × String))
  | [] => some []
  | a :: b :: c :: rest => do return (a, b, c) :: (← triples rest)
  | _ => none

/-- A record place: a parameter, a local, or a field of one. -/
partial def placeOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] => true
  | .arr #[.str "field", _, _, b] => placeOk b
  | _ => false

/-- Tags of the expressions `AeneasJsCoreCheck.readE` reads. -/
partial def exprOk : Json → Bool
  | .arr #[.str "param", _] | .arr #[.str "local", _] | .arr #[.str "literal", _]
  | .arr #[.str "boolean", _] | .arr #[.str "byte_literal", _] | .arr #[.str "unit"] => true
  | .arr #[.str "u64_literal", _] => true
  | .arr #[.str "enum_literal", _, _] => true
  | .arr #[.str "not", a] | .arr #[.str "bit_not", a] | .arr #[.str "enum_tag", _, a] => exprOk a
  | .arr #[.str "cast", .str t, a] => (t == "usize" || t == "u32" || t == "u8") && exprOk a
  | .arr #[.str "byte_slice_len", .arr #[.str "param", _]] => true
  | .arr #[.str "field", _, _, b] => placeOk b
  | .arr #[.str t, a, b] =>
    ["less", "greater", "less_equal", "greater_equal", "equal", "different", "bit_and", "bit_or", "bit_xor", "wrapping_add", "wrapping_sub", "wrapping_shl", "wrapping_shr",
      "u64_less", "u64_greater", "u64_less_equal", "u64_greater_equal"].contains t &&
      exprOk a && exprOk b
  | _ => false

/-- A record literal whose fields are expressions or record literals. -/
partial def recordOk : Json → Bool
  | .arr #[.str "record", _, .arr es] => es.all recordOk
  | e => exprOk e

/-- A value `readR` reads: a record literal, an option or an expression. -/
def valueOk : Json → Bool
  | .arr #[.str "record", _, .arr es] => es.all recordOk
  | .arr #[.str "some", e] => exprOk e
  | .arr #[.str "none", _] => true
  | .arr #[.str "result_ok", _, e] | .arr #[.str "result_err", _, e] => exprOk e
  | e => exprOk e

mutual
/-- Tags of the loop steps `chkS` reads. -/
partial def stepOk : Json → Bool
  | .arr #[.str "continue", .arr es] => es.all exprOk
  | .arr #[.str "done", e] => valueOk e
  | .arr #[.str "branch", c, y, n] => exprOk c && stepOk y && stepOk n
  | .arr #[.str "bind", _, v, b] => boundOk v && stepOk b
  | .arr #[.str "panic"] => true
  | _ => false

/-- Tags of the bound values `chkB` reads. -/
partial def boundOk : Json → Bool
  | .arr #[.str "ret", e] => valueOk e
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] | .arr #[.str "div", a, b] | .arr #[.str "rem", a, b]
  | .arr #[.str "mul", a, b] =>
    exprOk a && exprOk b
  | .arr #[.str "byte_slice_get", .arr #[.str "param", _], i] => exprOk i
  | .arr #[.str "shl", a, b] | .arr #[.str "shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "u8_add", a, b] | .arr #[.str "u8_sub", a, b] | .arr #[.str "u8_mul", a, b]
  | .arr #[.str "u8_div", a, b] | .arr #[.str "u8_rem", a, b] => exprOk a && exprOk b
  | .arr #[.str "u64_add", a, b] | .arr #[.str "u64_sub", a, b] => exprOk a && exprOk b
  | .arr #[.str "loop", _, _, .arr init, body] => init.all exprOk && stepOk body
  | .arr #[.str "call", .str _, .arr args] => args.all exprOk
  | .arr #[.str "branch", c, y, n] => exprOk c && boundOk y && boundOk n
  | _ => false
end

/-- Tags of the trees `chkT` reads. -/
partial def treeOk : Json → Bool
  | .arr #[.str "ret", e] => valueOk e
  | .arr #[.str "add", a, b] | .arr #[.str "sub", a, b] | .arr #[.str "div", a, b] | .arr #[.str "rem", a, b]
  | .arr #[.str "mul", a, b] =>
    exprOk a && exprOk b
  | .arr #[.str "shl", a, b] | .arr #[.str "shr", a, b] => exprOk a && exprOk b
  | .arr #[.str "u8_add", a, b] | .arr #[.str "u8_sub", a, b] | .arr #[.str "u8_mul", a, b]
  | .arr #[.str "u8_div", a, b] | .arr #[.str "u8_rem", a, b] => exprOk a && exprOk b
  | .arr #[.str "u64_add", a, b] | .arr #[.str "u64_sub", a, b] => exprOk a && exprOk b
  | .arr #[.str "branch", c, y, n] => exprOk c && treeOk y && treeOk n
  | .arr #[.str "bind", _, v, body] => boundOk v && treeOk body
  | .arr #[.str "panic"] | .arr #[.str "assert_fail"] => true
  | .arr #[.str "loop", _, _, .arr init, body] => init.all exprOk && stepOk body
  | .arr #[.str "call", .str _, .arr args] => args.all exprOk
  | .arr #[.str "match_option", .arr #[.str "local", _], n, s] => treeOk n && treeOk s
  | .arr #[.str "match_result", .arr #[.str "local", _], o, e] => treeOk o && treeOk e
  | .arr #[.str "match_enum", _, s, .arr arms] => exprOk s && arms.all fun
    | .arr #[_, t] => treeOk t
    | _ => false
  | _ => false

structure Param where
  ty : String     -- JsCore type
  lean : String   -- Lean binder type
  value : String  -- AeneasScalar value constructor
  bytes : Bool := false
  /-- A record parameter: its record id (passed as an object of its named fields). -/
  record : Option Nat := none
  /-- A payload enum parameter: its record id (passed as `{ $tag, key: field, … }`). -/
  pay : Option Nat := none

def param? : Json → Option Param
  | .str "u32" => some ⟨".u32", "U32", "AeneasScalar.Value.uint", false, none, none⟩
  | .str "bool" => some ⟨".bool", "Bool", "AeneasScalar.Value.boolean", false, none, none⟩
  | .str "u8" => some ⟨".u8", "U8", "AeneasScalar.Value.byte", false, none, none⟩
  | .str "u64" => some ⟨".u64", "U64", "AeneasScalar.Value.long", false, none, none⟩
  | .str "byte_slice" => some ⟨".bytes", "Slice U8", "AeneasScalar.Value.bytes", true, none, none⟩
  | _ => none

/-- A record parameter of `u32`/`bool` fields with distinct names (`records` holds
each record's name and its fields' names and types). -/
def recordParam? (art : String) (records : List (String × List (String × String))) : Json → Option Param
  | j => match j.getObjValAs? Nat "record" with
    | .ok id => match records[id]? with
      | some (name, fields) =>
        let fty : String → Option String
          | "u32" => some ".u32"
          | "bool" => some ".bool"
          | _ => none
        match fields.mapM fun (f, t) => (fty t).map fun t => s!"({reprStr f}, {t})" with
        | some fs => if fields.isEmpty || (fields.map (·.1)).eraseDups.length != fields.length then none
          else some ⟨s!".obj [{", ".intercalate fs}]", s!"_root_.{name}", s!"{art}.encodeRecord{id}", false, some id, none⟩
        | none => none
      | none => none
    | .error _ => none

/-- A payload enum parameter whose variants' fields are `u32`/`bool` (`views`
gives each payload enum record's variants with the slots their keys read). -/
def payParam? (art : String) (records : List (String × List (String × String)))
    (views : List (Nat × List (String × List (String × Nat)))) : Json → Option Param
  | j => match j.getObjValAs? Nat "record" with
    | .ok id => match records[id]?, views.lookup id with
      | some (name, fields), some variants =>
        let scalar (slot : Nat) := match fields[slot]? with
          | some (_, "u32") | some (_, "bool") => true
          | _ => false
        if variants.all (fun (_, keys) => keys.all fun (_, slot) => slot != 0 && scalar slot) then
          some { ty := s!"(AeneasJsCoreCheck.payTy tab {id})", lean := s!"_root_.{name}",
                 value := s!"{art}.encodeRecord{id}", pay := some id }
        else none
      | _, _ => none
    | .error _ => none

/-- The codec of a scalar `Result` payload. -/
def scalarEnc? : String → Option String
  | "u32" => some "AeneasScalar.Value.uint"
  | "bool" => some "AeneasScalar.Value.boolean"
  | "u8" => some "AeneasScalar.Value.byte"
  | "u64" => some "AeneasScalar.Value.long"
  | _ => none

/-- How the artifact encodes a result, when the checker relates it. -/
def encoder? (art : String) (multi : Bool) : Json → Option String
  | .str "u32" => some "AeneasScalar.Value.uint"
  | .str "bool" => some "AeneasScalar.Value.boolean"
  | .str "u8" => some "AeneasScalar.Value.byte"
  | .str "u64" => some "AeneasScalar.Value.long"
  | .str "unit" => some "AeneasScalar.Value.unit"
  | j => match j.getObjValAs? (Array String) "result" with
    | .ok #[ok, err] => match scalarEnc? ok, scalarEnc? err with
      | some a, some b => some s!"(AeneasScalar.encodeResult {a} {b})"
      | _, _ => none
    | _ => match j.getObjValAs? Nat "record", j.getObjValAs? Nat "enum", j.getObjValAs? String "option" with
      | .ok i, _, _ => if multi then some s!"{art}.encodeRecord{i}" else none
      | _, .ok i, _ => if multi then some s!"{art}.encodeEnum{i}" else none
      | _, _, .ok "u32" => some "(AeneasScalar.encodeOption AeneasScalar.Value.uint)"
      | _, _, .ok "bool" => some "(AeneasScalar.encodeOption AeneasScalar.Value.boolean)"
      | _, _, _ => none

def ident (index : Nat) (exported : String) : String :=
  s!"e{index}_{exported}".map fun c => if c.isAlphanum then c else '_'

def certificateFor (art : String) (multi : Bool) (depth : Nat) (entry exported callee : String) (index : Nat)
    (params : List Param) (enc : String) (direct : Bool) : String :=
  let decision := if direct then "decide_closed_kernel" else "decide +kernel"
  let e := reprStr entry
  let x := reprStr exported
  let id := ident index exported
  let program := if multi then s!"{art}.program{index}" else s!"{art}.program"
  let source := if multi then s!"{art}.source_eq{index}" else s!"{art}.source_eq"
  let names := (List.range params.length).map (s!"p{·}")
  let binders := " ".intercalate ((params.zip names).map fun (p, n) => s!"({n} : {p.lean})") ++
    String.join ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"\n    (small_{n} : ({n}.val.length : Int) ≤ u32Max)" else none)
  let smalls := ", ".intercalate ((params.zip names).filterMap fun (p, n) =>
      if p.bytes then some s!"small_{n}" else none)
  let values := ", ".intercalate ((params.zip names).map fun (p, n) => s!"{p.value} {n}")
  let args := s!"([{values}].map AeneasJsCoreRead.input)"
  let tys := ", ".intercalate (params.map (·.ty))
  let model := s!"_root_.{callee} " ++ " ".intercalate names
  let good := s!"(by simp [AeneasJsCoreRead.Good{if smalls.isEmpty then "" else ", " ++ smalls}])"
  -- Record and payload enum parameters: the claim passes each record as an object
  -- of its named fields and each payload enum as `{ $tag, key: field, … }`
  -- (`inputK`); the checker sees their fields as the object's properties.
  let records := params.any fun p => p.record.isSome || p.pay.isSome
  let ids := ", ".intercalate (params.map fun p => match p.record, p.pay with
    | some r, _ => s!".record {r}"
    | _, some r => s!".pay {r}"
    | none, none => ".plain")
  let args := if records then s!"(List.zipWith (AeneasJsCoreCheck.inputK tab) [{ids}] [{values}])" else args
  let checked := if records then s!"AeneasJsCoreCheck.chkTopK tab (AeneasJsCoreCheck.calleeAt tab {depth})\n    [{ids}]"
    else s!"AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab {depth})\n    (AeneasJsCoreCheck.params {params.length})"
  let goodR := String.join ((params.zip names).map fun (p, n) => match p.record, p.pay with
    | some _, _ => "(.cons ⟨_, _, rfl, rfl, rfl, by decide, by simp [AeneasJsCoreCheck.GoodF]⟩ "
    | _, some _ => s!"(.cons (by cases {n} <;> exact ⟨_, rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, by decide +kernel,\n" ++
        "      by decide, by decide, by decide +kernel, by simp [AeneasJsCoreCheck.SlotsOk, AeneasJsCoreCheck.GoodF,\n" ++
        "        AeneasJsCoreCheck.ftyOf, AeneasJsCoreCheck.dty, AeneasJsCoreCheck.defOk]⟩) "
    | none, none => s!"(.cons (by simp [AeneasJsCoreCheck.GoodK, AeneasJsCoreRead.Good" ++
        (if p.bytes then s!", small_{n}" else "") ++ "]) ") ++ ".nil" ++
    String.join (params.map fun _ => ")")
  let agrees := if records then
      s!"  AeneasJsCoreCheck.export_agrees_k {id}_computes tab {art}.calls fns_ok {depth} [{ids}] {id}_checks [{values}]\n"
    else if multi then
      s!"  AeneasJsCoreCheck.export_agrees {id}_computes tab {art}.calls fns_ok {depth} {id}_checks [{values}]\n"
    else
      s!"  AeneasJsCoreCheck.export_agrees_single {id}_computes tab (fun _ => rfl) {depth} {id}_checks [{values}]\n"
  let good := if records then goodR ++ "\n   " else good
  let rejects := if records then
      "/- Wrong record arguments are not claimed to be refused yet (the executor's refusal\n" ++
      "theorem covers scalar and byte-slice parameters only). -/\n\n"
    else
      "/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/\n" ++
      s!"theorem {id}_rejects (inputs : List Input)\n" ++
      s!"    (bad : allOk (allocateAll [] inputs).2 (pad {params.length} (allocateAll [] inputs).1) [{tys}] = false) :\n" ++
      s!"    ∃ fuel, callExport fuel program {e} {x} inputs = .error .thrown :=\n" ++
      s!"  rejects_of {id}_computes inputs bad\n\n"
  s!"/-- The tree the symbolic executor reads from the export `{exported}`. -/\n" ++
  s!"def {id}_tree : Tree := ((symExport 1000 program {e} {x} [{tys}]).map Tree.canon).getD Tree.panic\n\n" ++
  s!"theorem {id}_computes :\n    (symExport 1000 program {e} {x} [{tys}]).map Tree.canon = some {id}_tree.canon := by\n" ++
  s!"  {decision}\n\n" ++
  s!"/-- The checker relates that tree to the tree Aeneas exported for `{callee}`. -/\n" ++
  s!"theorem {id}_checks : {checked} {program} {id}_tree = true :=" ++
  (if direct then s!" by\n  {decision}\n\n"
   else "\n  AeneasJsCoreCheck.of_kernelOnly (by decide +kernel)\n\n") ++
  s!"/-- Calling `{exported}` returns what `{callee}` returns, and throws where it panics. -/\n" ++
  s!"theorem {id}_agrees {binders} :\n" ++
  s!"    (∀ r, {model} = .ok r →\n" ++
  s!"      ∃ fuel w h, callExport fuel program {e} {x} {args} = .ok (w, h) ∧\n" ++
  s!"        AeneasJsCoreCheck.Returns tab ({enc} r) w h) ∧\n" ++
  s!"    (∀ err, {model} = .fail err → AeneasJsCoreCheck.Claim tab.lax err →\n" ++
  s!"      ∃ fuel, callExport fuel program {e} {x} {args} = .error .thrown) :=\n" ++
  agrees ++
  s!"    {good} rfl {enc} ({source} " ++ " ".intercalate names ++ ")\n\n" ++
  rejects

/-- The table of record field names, inlined callees and whether unchecked `+` is accepted. -/
def tableFor (art : String) (multi : Bool) (records : List (List String)) (functions : List (String × Nat))
    (lax : Bool) (views : List (Nat × List (String × List (String × Nat))) := [])
    (defaults : List (Nat × List String) := []) : String :=
  let names := String.join (records.zipIdx.map fun (fs, i) =>
    s!"    if i = {i} then some {reprStr fs} else\n")
  let fns := if multi then
      "  fns := fun f =>\n" ++ String.join (functions.map fun (f, i) =>
        s!"    if f = {reprStr f} then some {art}.program{i} else\n") ++ "    none\n"
    else "  fns := fun _ => none\n"
  "/-- Record field names, the functions calls may inline, and whether JavaScript `+`\n" ++
  "may stand for a checked Rust addition (then overflow is not claimed to throw). -/\n" ++
  "def tab : AeneasJsCoreCheck.Tab where\n" ++
  (if records.isEmpty then "  names := fun _ => none\n" else "  names := fun i =>\n" ++ names ++ "    none\n") ++
  fns ++
  s!"  lax := {lax}\n" ++
  (if views.isEmpty then "" else "  views := fun i =>\n" ++ String.join (views.map fun (i, v) =>
    s!"    if i = {i} then some {reprStr v} else\n") ++ "    none\n") ++
  (if defaults.isEmpty then "" else "  defaults := fun i =>\n" ++ String.join (defaults.map fun (i, ds) =>
    s!"    if i = {i} then some [{", ".intercalate ds}] else\n") ++ "    none\n") ++ "\n"

/-- Each inlined callee computes as its artifact tree. -/
def fnsOkFor (art : String) (functions : List (String × Nat × Nat)) (hasCallOk : Nat → Bool := fun _ => false) : String :=
  let each := String.join (functions.map fun (f, i, arity) =>
    s!"theorem fn_ok{i} (vs : List AeneasScalar.Value) :\n" ++
    s!"    {art}.calls {reprStr f} vs = .fail .undef ∨\n" ++
    s!"      {art}.calls {reprStr f} vs = AeneasScalar.evalCalls {art}.calls vs [] {art}.program{i} := by\n" ++
    (if hasCallOk i then s!"  exact {art}.call_ok{i} vs\n\n" else
    s!"  rw [{art}.calls_lookup{i}]; unfold {art}.callDecoder{i}; split\n" ++
    s!"  · exact .inr ({art}.source_eq{i}" ++ String.join ((List.range arity).map fun _ => " _") ++ ").symm\n" ++
    "  · exact .inl rfl\n\n"))
  let cases := String.join (functions.map fun (f, i, _) =>
    s!"  by_cases h{i} : f = {reprStr f}\n" ++
    s!"  · subst h{i}; simp [tab] at h; subst h; exact fn_ok{i} vs\n")
  each ++
  s!"theorem fns_ok : AeneasJsCoreCheck.FnsOk tab {art}.calls := by\n" ++
  "  intro f t h vs\n" ++ cases ++
  "  simp [tab, " ++ ", ".intercalate (functions.map fun (_, i, _) => s!"h{i}") ++ "] at h\n\n"

def main (args : List String) : IO UInt32 := do
  let lax := args.head? == some "--lax"
  let args := if lax then args.drop 1 else args
  let direct := args.head? == some "--direct-kernel"
  let args := if direct then args.drop 1 else args
  let ns :: output :: artModule :: artFile :: unitFile :: manifestFile :: entry :: rest := args
    | throw (IO.userError "usage: ValidateAeneasJsMain.lean [--lax] [--direct-kernel] NAMESPACE CERTIFICATE.lean ARTIFACT_MODULE ARTIFACT.lean UNIT.json MANIFEST.json ENTRY (SPECIFIER FILE INCLUDE_PATH)+")
  let some modules := triples rest
    | throw (IO.userError "modules are given as SPECIFIER FILE INCLUDE_PATH triples")
  let artText ← IO.FS.readFile artFile
  let multi := (artText.splitOn "namespace AeneasCallsArtifact").length > 1
  let art := if multi then "AeneasCallsArtifact" else "AeneasScalarArtifact"
  let unit ← IO.ofExcept (Json.parse (← IO.FS.readFile unitFile))
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestFile))
  let functions ← IO.ofExcept (unit.getObjValAs? (Array Json) "functions")
  let exports ← IO.ofExcept (manifest.getObjValAs? (Array Json) "exports")
  let typed : List (String × List (String × String)) := match unit.getObjValAs? (Array Json) "records" with
    | .ok rs => rs.toList.map fun r =>
      ((r.getObjValAs? String "name").toOption.getD "", match r.getObjValAs? (Array Json) "fields" with
        | .ok fs => fs.toList.filterMap fun f => match f.getObjValAs? String "name", f.getObjValAs? String "ty" with
          | .ok n, .ok t => some (n, t)
          | .ok n, .error _ => some (n, "")
          | _, _ => none
        | .error _ => [])
    | .error _ => []
  let records : List (List String) := typed.map fun (_, fs) => fs.map (·.1)
  -- Payload enum views from the manifest: variant `V`'s field `i` reads the
  -- record slot named `V_i`, as the emitter reads it.
  let viewSpecs := (manifest.getObjValAs? (Array Json) "payload_views").toOption.getD #[]
  let mut views : List (Nat × List (String × List (String × Nat))) := []
  for spec in viewSpecs do
    let id ← IO.ofExcept (spec.getObjValAs? Nat "record")
    let vs ← IO.ofExcept (spec.getObjValAs? (Array (String × Array String)) "variants")
    let some fields := records[id]? | throw (IO.userError "payload view names an unknown record")
    let mut variants := []
    for (variant, keys) in vs do
      let mut shown := []
      for (key, k) in keys.toList.zipIdx do
        let some slot := fields.findIdx? (· == s!"{variant}_{k}")
          | throw (IO.userError "payload view field has no record slot")
        shown := shown ++ [(key, slot)]
      variants := variants ++ [(variant, shown)]
    views := views ++ [(id, variants)]
  -- What each slot of a payload enum record holds when its variant does not use
  -- it, as the exporter encodes it (slot 0 is the tag).
  let defaults : List (Nat × List String) := views.filterMap fun (id, _) => do
    let (_, fields) ← typed[id]?
    let ds ← fields.mapM fun (_, t) => match t with
      | "u32" => some ".lit 0"
      | "bool" => some ".boolean false"
      | _ => none
    return (id, ds)
  let mut callees : List (String × Nat × Nat) := []
  let mut i := 0
  for fn in functions do
    let name ← IO.ofExcept (fn.getObjValAs? String "name")
    let ps ← IO.ofExcept (fn.getObjValAs? (Array Json) "parameters")
    callees := callees ++ [(name, i, ps.size)]
    i := i + 1
  let mut texts : List (String × String × String) := []
  for (spec, file, incl) in modules do
    texts := texts ++ [(spec, ← IO.FS.readFile file, incl)]
  if (JsCore.Parse.parseProgram (texts.map fun (s, t, _) => (s, t))).isNone then
    IO.eprintln "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore."
    return 1
  let depth := functions.size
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
    let params := ps.toList.filterMap fun p => (param? p).or (if multi then (payParam? art typed views p).or (recordParam? art typed p) else none)
    if params.length != ps.size then
      skipped := skipped ++ [s!"{exported}: a parameter is not u32, u8, u64, bool, a byte slice, a record of u32 and bool fields or a payload enum of such fields"]
    else if let some enc := encoder? art multi result then
      if !treeOk tree then
        skipped := skipped ++ [s!"{exported}: the tree uses something the checker does not cover yet"]
      else
        body := body ++ certificateFor art multi depth entry exported callee index params enc direct
        certified := certified ++ [exported]
        let id := ident index exported
        axioms := axioms ++ [s!"{id}_agrees"] ++
          (if params.any (fun p => p.record.isSome || p.pay.isSome) then [] else [s!"{id}_rejects"])
    else
      skipped := skipped ++ [s!"{exported}: the result is not u32, u8, u64, bool, unit, a record, a field-less enum, an option of u32 or bool or a result of u32, u8 or bool"]
  let mut sources := ""
  let mut keyed : List String := []
  let mut k := 0
  for (spec, text, incl) in texts do
    sources := sources ++
      s!"def javascript{k} : String := " ++ reprStr text ++ "\n\n" ++
      s!"def characters{k} : List Char := " ++ reprStr text.toList ++ "\n\n" ++
      s!"theorem characters_match{k} : String.ofList characters{k} = javascript{k} := by rfl\n\n" ++
      "-- Independently read the browser artifact during elaboration.\n" ++
      s!"theorem bytes_match{k} : javascript{k} = include_str {reprStr incl} := by rfl\n\n"
    keyed := keyed ++ [s!"({reprStr spec}, characters{k})"]
    k := k + 1
  let skippedText := String.join (skipped.map fun s => s!"-- Not certified: {s}\n")
  let table := tableFor art multi records (callees.map fun (f, i, _) => (f, i)) lax views defaults
  let fnsOk := if multi && !certified.isEmpty then fnsOkFor art callees (fun i => (artText.splitOn s!"theorem call_ok{i} ").length > 1) else ""
  let certificate :=
    (if direct then "import JsCoreDecide\n" else "") ++
    s!"import JsCoreParse\nimport AeneasJsCoreCheck\nimport {artModule}\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n" ++
    -- A refuted `decide +kernel` makes the elaborator re-reduce the claim to word its error,
    -- which can exhaust memory; a heartbeat cap makes it fall back to the kernel error.
    "set_option maxHeartbeats 50000\n\n" ++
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
    table ++ fnsOk ++
    body ++
    s!"end {ns}\n" ++ String.join (axioms.map fun t => s!"#print axioms {ns}.{t}\n")
  IO.FS.writeFile output certificate
  IO.println s!"Aeneas exports certified: {certified.length} ({", ".intercalate certified}); not certified: {skipped.length}."
  for s in skipped do IO.println s!"  not certified: {s}"
  return 0
