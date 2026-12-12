import CompactScanner

/-!
Exact concrete syntax for the two structured layouts. The expressions,
write sources and destinations, branches, returns, back edges and private
pair adapter are generated from the same syntax that the proof executes.
The fixed helper and binding layouts are part of the recognition rule.
-/
namespace CompactScanner.Text
open JsCarriedLoop

abbrev Text := List Char
open Lean in
local macro:max "c% " s:str : term => return quote s.getString.toList

def name (id : Char) : Text := ['$', id]
def digit (n : Nat) := Nat.toDigits 10 n

def slot : Route → Slot → Text
  | .llbc, .x => c% "$o"
  | .llbc, .y => c% "$p"
  | .llbc, .i => c% "$q"
  | .aeneas, .x => c% "$E"
  | .aeneas, .y => c% "$F"
  | .aeneas, .i => c% "$G"

def temp (r : Route) (id : Nat) : Text :=
  let ids := match r with
    | .llbc => ['r', 't', 'u', 'v', 'y']
    | .aeneas => ['H', 'I', 'J', 'K', 'L']
  match ids[id]? with
  | some c => name c
  | none => c% "$tmp" ++ digit id

def atom (r : Route) : Atom → Text
  | .slot s => slot r s
  | .tmp i => temp r i
  | .lit n => digit n

def test (r : Route) : Test → Text
  | .lt a b => atom r a ++ c% " < " ++ atom r b
  | .eq a b => atom r a ++ c% " === " ++ atom r b

def indexCheck (tab dst src : Text) : Text :=
  tab ++ c% "let " ++ dst ++ c% " = " ++ src ++ c% ";\n" ++
  tab ++ c% "if (!(typeof " ++ dst ++ c% " === \"bigint\" || Number.isInteger(" ++ dst ++
    c% ")) || " ++ dst ++ c% " < 0 || " ++ dst ++ c% " >= 0xffffffff) {\n" ++
  tab ++ c% "\tthrow new Error(\"Rust panic\");\n" ++ tab ++ c% "}\n" ++
  tab ++ c% "if (typeof " ++ dst ++ c% " === \"bigint\") {\n" ++
  tab ++ c% "\t" ++ dst ++ c% " = Number(" ++ dst ++ c% ");\n" ++ tab ++ c% "}\n"

def decl (tab dst rhs : Text) :=
  tab ++ c% "const " ++ dst ++ c% " = " ++ rhs ++ c% ";\n"

def binding (r : Route) (tab : Text) (id : Nat) (op : Op) : Text :=
  let dst := temp r id
  let view := match r with | .llbc => c% "$n" | .aeneas => c% "$A"
  let add := match r with | .llbc => c% "$f" | .aeneas => c% "$s"
  match op with
  | .length => decl tab dst (view ++ c% ".length")
  | .indexGuard src => indexCheck tab dst (slot r src)
  | .load i => decl tab dst (view ++ c% "[" ++ atom r i ++ c% "]")
  | .checkedAdd s n => decl tab dst (add ++ c% "(" ++ slot r s ++ c% ", " ++ digit n ++ c% ")")

def block (r : Route) (tab : Text) : Body → Text
  | .bind id rhs rest => binding r tab id rhs ++ block r tab rest
  | .write dst src rest =>
      tab ++ slot r dst ++ c% " = " ++ atom r src ++ c% ";\n" ++ block r tab rest
  | .branch saved neg cond yes no =>
      let expr := test r cond
      let (before, guard) := match saved with
        | some id => (decl tab (name id) expr, (if neg then c% "!" else []) ++ name id)
        | none => ([], if neg then c% "!(" ++ expr ++ c% ")" else expr)
      before ++ tab ++ c% "if (" ++ guard ++ c% ") {\n" ++ block r (tab ++ c% "\t") yes ++
        tab ++ c% "}\n" ++ block r tab no
  | .cont => tab ++ c% "continue;\n"
  | .ret a b => tab ++ c% "return [" ++ slot r a ++ c% ", " ++ slot r b ++ c% "];\n"

def checkU32 : Text :=
  c% "function $a($b) {\n\tif (Number.isInteger($b)) {\n" ++
  c% "\t\tif ($b < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n" ++
  c% "\t\tif ($b > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n" ++
  c% "\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\n"

def converter (fn arg a b : Text) : Text :=
  c% "function " ++ fn ++ c% "(" ++ arg ++ c% ") {\n\treturn {\n" ++
  c% "\t\t[\"" ++ a ++ c% "\"]: " ++ arg ++ c% "[0],\n" ++
  c% "\t\t[\"" ++ b ++ c% "\"]: " ++ arg ++ c% "[1]\n\t};\n}\n"

def checkedAdd (fn a b sum : Text) : Text :=
  c% "function " ++ fn ++ c% "(" ++ a ++ c% ", " ++ b ++ c% ") {\n" ++
  decl c% "\t" sum (a ++ c% " + " ++ b) ++
  c% "\tif (" ++ sum ++ c% " > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n" ++
  c% "\t} else {}\n\treturn " ++ sum ++ c% ";\n}\n"

def projection : Projection → Text
  | .first => c% "$n[0]"
  | .second => c% "$n[1]"

def preamble : Adapter → Text
  | .direct initial =>
    converter c% "$d" c% "$e" c% "phase" c% "headings" ++
    checkedAdd c% "$f" c% "$g" c% "$h" c% "$i" ++
    c% "function $j($k, $l, $m) {\n\tlet $n = $k;\n\tlet $o = $l;\n\tlet $p = $m;\n" ++
    c% "\tlet $q = " ++ digit initial ++ c% ";\n"
  | .repack initial a b =>
    converter c% "$d" c% "$f" c% "phase" c% "headings" ++
    converter c% "$e" c% "$g" c% "fst" c% "snd" ++
    c% "function $h($j, $k, $l) {\n" ++ decl c% "\t" c% "$m" (digit initial) ++
    decl c% "\t" c% "$n" c% "$i($j, $k, $l, $m)" ++
    decl c% "\t" c% "$o" (projection a) ++ decl c% "\t" c% "$p" (projection b) ++
    c% "\tconst $q = [$o, $p];\n\treturn $q;\n}\n" ++
    checkedAdd c% "$s" c% "$t" c% "$u" c% "$v" ++
    c% "function $i($w, $x, $y, $z) {\n\tlet $A = $w;\n" ++
    c% "\tlet $B = $x;\n\tlet $C = $y;\n\tlet $D = $z;\n" ++
    c% "\tlet $E = $x;\n\tlet $F = $y;\n\tlet $G = $z;\n"

def wrapper (r : Route) : Text :=
  let (entry, view, x, y, call) := match r with
    | .llbc => (c% "$z", c% "$A", c% "$B", c% "$C", c% "$j")
    | .aeneas => (c% "$M", c% "$N", c% "$O", c% "$P", c% "$h")
  let args := c% "(" ++ view ++ c% ", " ++ x ++ c% ", " ++ y ++ c% ")"
  c% "function " ++ entry ++ args ++ c% " {\n" ++
  c% "\tif (!(" ++ view ++ c% " instanceof Uint8Array) || " ++ view ++ c% ".length > 0xffffffff) {\n" ++
  c% "\t\tthrow new TypeError(\"Expected a Rust byte slice\");\n\t}\n" ++
  c% "\t$a(" ++ x ++ c% ");\n\t$a(" ++ y ++ c% ");\n" ++
  c% "\treturn $d(" ++ call ++ args ++ c% ");\n}\n" ++
  c% "export { " ++ entry ++ c% " as scan };\n"

def renderBody (r : Route) (program : Body) : String :=
  String.ofList (checkU32 ++ preamble (adapter r) ++ c% "\twhile (true) {\n" ++
    block r c% "\t\t" program ++ c% "\t}\n}\n" ++ wrapper r)

def render (r : Route) : String := renderBody r (body r)

end CompactScanner.Text
