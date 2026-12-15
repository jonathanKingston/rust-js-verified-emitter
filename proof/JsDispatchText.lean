import JsDispatch
import Lean

/-!
Canonical spelling of the restricted dispatch syntax. Equality with this
rendering is the entire admission rule. No token deletion, normalization or
external parser is trusted. All binding names are derived from their position.
-/
namespace JsDispatch.Text

abbrev Chars := List Char

-- Literal character lists keep the kernel out of repeated UTF-8 decoding.
open Lean in
local macro:max "c% " s:str : term => return quote s.getString.toList

def binder (id : Nat) (kind : Chars) := c% "$s" ++ Nat.toDigits 10 id ++ c% "_" ++ kind

/-- Static cap check from the numeric-index builder. The BigInt arm is
retained verbatim even though execution here only admits number indices. -/
def indexCheck (dst src : Chars) : Chars :=
  c% "\t\t\tlet " ++ dst ++ c% " = " ++ src ++ c% ";\n" ++
  c% "\t\t\tif (typeof " ++ dst ++ c% " === \"bigint\") {\n" ++
  c% "\t\t\t\tif (" ++ dst ++ c% " < 0n) {\n" ++
  c% "\t\t\t\t\tthrow new Error(\"Rust panic\");\n\t\t\t\t} else {}\n" ++
  c% "\t\t\t\tif (" ++ dst ++ c% " >= 4294967295n) {\n" ++
  c% "\t\t\t\t\tthrow new Error(\"Rust panic\");\n\t\t\t\t} else {}\n" ++
  c% "\t\t\t\t" ++ dst ++ c% " = Number(" ++ dst ++ c% ");\n" ++
  c% "\t\t\t} else {\n" ++
  c% "\t\t\t\tif (Number.isInteger(" ++ dst ++ c% ")) {\n" ++
  c% "\t\t\t\t\tif (" ++ dst ++ c% " < 0) {\n" ++
  c% "\t\t\t\t\t\tthrow new Error(\"Rust panic\");\n\t\t\t\t\t} else {}\n" ++
  c% "\t\t\t\t\tif (" ++ dst ++ c% " >= 0xffffffff) {\n" ++
  c% "\t\t\t\t\t\tthrow new Error(\"Rust panic\");\n\t\t\t\t\t} else {}\n" ++
  c% "\t\t\t\t} else {\n\t\t\t\t\tthrow new Error(\"Rust panic\");\n\t\t\t\t}\n\t\t\t}\n"

def decl (dst rhs : Chars) := c% "\t\t\tconst " ++ dst ++ c% " = " ++ rhs ++ c% ";\n"

def binding (env : List Chars) (id : Nat) (op : Op) : Option (Chars × Chars) := do
  let dst := binder id c% "value"
  match op with
  | .copy s => return (dst, decl dst (← env[s]?))
  | .lit n => return (dst, decl dst (Nat.toDigits 10 n))
  | .length v => return (dst, decl dst ((← env[v]?) ++ c% ".length"))
  | .lt x y => return (dst, decl dst ((← env[x]?) ++ c% " < " ++ (← env[y]?)))
  | .eq x y => return (dst, decl dst ((← env[x]?) ++ c% " === " ++ (← env[y]?)))
  | .indexGuard i =>
      let idx := binder id c% "byteIndex"
      return (idx, indexCheck idx (← env[i]?))
  | .load v i => return (dst, decl dst ((← env[v]?) ++ c% "[" ++ (← env[i]?) ++ c% "]"))
  | .add x y =>
      return (dst, decl dst (c% "$s6_checkedAddU32(" ++ (← env[x]?) ++ c% ", " ++ (← env[y]?) ++ c% ")"))

def edge (indent : Chars) (env : List Chars) (e : Edge) : Option Chars := do
  let args ← e.slots.mapM (fun i => env[i]?)
  return indent ++ c% "$s15_incoming = [\n" ++
    List.intercalate c% ",\n" (args.map fun a => indent ++ c% "\t" ++ a) ++ c% "\n" ++
    indent ++ c% "];\n" ++ indent ++ c% "$s14_state = " ++ Nat.toDigits 10 e.state ++ c% ";\n" ++
    indent ++ c% "continue;\n"

def body (exit : Exit) : List Op → Nat → List Chars → Option Chars
  | op :: ops, id, env => do
      let (dst, text) ← binding env id op
      return text ++ (← body exit ops (id + 1) (env ++ [dst]))
  | [], id, env => do
      match exit with
      | .jump e => edge c% "\t\t\t" env e
      | .branch t yes no =>
          return c% "\t\t\tif (" ++ (← env[t]?) ++ c% ") {\n" ++ (← edge c% "\t\t\t\t" env yes) ++
            c% "\t\t\t} else {\n" ++ (← edge c% "\t\t\t\t" env no) ++ c% "\t\t\t}\n"
      | .ret a b =>
          let dst := binder id c% "value"
          return decl dst (c% "[" ++ (← env[a]?) ++ c% ", " ++ (← env[b]?) ++ c% "]") ++
            c% "\t\t\treturn " ++ dst ++ c% ";\n"

def block (first pc : Nat) (b : Block) : Option Chars := do
  let args := (List.range b.arity).map fun i => binder (first + i) c% "argument"
  let reads := args.zipIdx.map fun (arg, i) => decl arg (c% "$s15_incoming[" ++ Nat.toDigits 10 i ++ c% "]")
  return c% "\t\tif ($s14_state === " ++ Nat.toDigits 10 pc ++ c% ") {\n" ++ List.flatten reads ++
    (← body b.exit b.body (first + b.arity) args) ++ c% "\t\t} else {}\n"

def blocks : List Block → Nat → Option (Chars × Nat)
  | [], first => some (c% "", first - 1)
  | b :: bs, first => do
      let here ← block first bs.length b
      let extra := match b.exit with | .ret .. => 1 | _ => 0
      let (rest, entry) ← blocks bs (first + b.arity + b.body.length + extra + 1)
      return (here ++ rest, entry)

/-- Fixed guard helpers, record projection, checked addition and kernel prologue. -/
def header : Chars :=
  c% "function $s0_checkU32($s1_value) {\n" ++
  c% "\tif (Number.isInteger($s1_value)) {\n" ++
  c% "\t\tif ($s1_value < 0) {\n" ++
  c% "\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n" ++
  c% "\t\t}\n" ++
  c% "\t\tif ($s1_value > 0xffffffff) {\n" ++
  c% "\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n" ++
  c% "\t\t}\n" ++
  c% "\t} else {\n" ++
  c% "\t\tthrow new RangeError(\"Expected a Rust u32\");\n" ++
  c% "\t}\n" ++
  c% "}\n" ++
  c% "function $s2_checkBool($s3_value) {\n" ++
  c% "\tif (typeof $s3_value !== \"boolean\") {\n" ++
  c% "\t\tthrow new TypeError(\"Expected a Rust bool\");\n" ++
  c% "\t}\n" ++
  c% "}\n" ++
  c% "function $s4_recordObject($s5_record) {\n" ++
  c% "\treturn {\n" ++
  c% "\t\t[\"phase\"]: $s5_record[0],\n" ++
  c% "\t\t[\"headings\"]: $s5_record[1]\n" ++
  c% "\t};\n" ++
  c% "}\n" ++
  c% "function $s6_checkedAddU32($s7_left, $s8_right) {\n" ++
  c% "\tconst $s9_sum = $s7_left + $s8_right;\n" ++
  c% "\tif ($s9_sum > 0xffffffff) {\n" ++
  c% "\t\tthrow new Error(\"Rust panic\");\n" ++
  c% "\t} else {}\n" ++
  c% "\treturn $s9_sum;\n" ++
  c% "}\n" ++
  c% "function $s10_kernel($s11_argument, $s12_argument, $s13_argument) {\n" ++
  c% "\tlet $s14_state = 0;\n" ++
  c% "\tlet $s15_incoming = [\n" ++
  c% "\t\t$s11_argument,\n" ++
  c% "\t\t$s12_argument,\n" ++
  c% "\t\t$s13_argument\n" ++
  c% "\t];\n" ++
  c% "\twhile (true) {\n"

def footer (id : Nat) : Chars :=
  let entry := binder id c% "entry"
  let view := binder (id + 1) c% "argument"
  let phase := binder (id + 2) c% "argument"
  let count := binder (id + 3) c% "argument"
  let args := c% "(" ++ view ++ c% ", " ++ phase ++ c% ", " ++ count ++ c% ")"
  c% "\t\tthrow new Error(\"Rust panic\");\n\t}\n}\n" ++
  c% "function " ++ entry ++ args ++ c% " {\n" ++
  c% "\tif (!(" ++ view ++ c% " instanceof Uint8Array) || " ++ view ++ c% ".length > 0xffffffff) {\n" ++
  c% "\t\tthrow new TypeError(\"Expected a Rust byte slice\");\n\t}\n" ++
  c% "\t$s0_checkU32(" ++ phase ++ c% ");\n\t$s0_checkU32(" ++ count ++ c% ");\n" ++
  c% "\treturn $s4_recordObject($s10_kernel" ++ args ++ c% ");\n}\n" ++
  c% "export { " ++ entry ++ c% " as scan };\n"

def render (program : Program) : Option Chars := do
  let (states, entry) ← blocks program.reverse 17
  return header ++ states ++ footer entry

end JsDispatch.Text
