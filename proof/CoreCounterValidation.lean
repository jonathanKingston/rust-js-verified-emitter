import CounterValidation

/- Translation validation for the actual opt-in mixed counter module. Helpers
are checked byte-for-byte in the preamble and modelled by the existing checked
primitive contracts; native arithmetic/Error refinement remains an assumption. -/
set_option Aeneas.customDoElab false
namespace CoreCounterValidation
open Aeneas Aeneas.Std CounterValidation

def preamble : String := "// Generated from Charon LLBC.\nfunction $bool(value) {\n  if (typeof value !== \"boolean\") throw new TypeError(\"Expected a Rust bool\");\n}\n\nfunction $u32(value) {\n  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {\n    throw new RangeError(\"Expected a Rust u32\");\n  }\n}\n\nfunction $s0_checkedAddU32($s1_left, $s2_right) {\n\tconst $s3_sum = $s1_left + $s2_right;\n\tif ($s3_sum > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s3_sum;\n}\nfunction $s4_checkedSubU32($s5_left, $s6_right) {\n\tconst $s7_sum = $s5_left - $s6_right;\n\tif ($s7_sum < 0) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s7_sum;\n}\n"

def symbols : List (String × Nat) := [("$s0_checkedAddU32", 1000), ("$s1_left", 1001), ("$s2_right", 1002), ("$s3_sum", 1003), ("$s4_checkedSubU32", 1004), ("$s5_left", 1005), ("$s6_right", 1006), ("$s7_sum", 1007), ("$s8_block", 1008), ("$s9_argument", 1009), ("$s10_argument", 1010), ("$s11_argument", 1011), ("$s12_argument", 1012), ("$s13_argument", 1013), ("$s14_value", 1014), ("$s15_value", 1015), ("$s16_value", 1016), ("$s17_value", 1017), ("$s18_block", 1018), ("$s19_argument", 1019), ("$s20_argument", 1020), ("$s21_argument", 1021), ("$s22_argument", 1022), ("$s23_argument", 1023), ("$s24_value", 1024), ("$s25_block", 1025), ("$s26_argument", 1026), ("$s27_argument", 1027), ("$s28_argument", 1028), ("$s29_value", 1029), ("$s30_value", 1030), ("$s31_value", 1031), ("$s32_block", 1032), ("$s33_argument", 1033), ("$s34_argument", 1034), ("$s35_argument", 1035), ("$s36_argument", 1036), ("$s37_argument", 1037), ("$s38_value", 1038), ("$s39_value", 1039), ("$s40_value", 1040), ("$s41_value", 1041), ("$s42_block", 1042), ("$s43_argument", 1043), ("$s44_argument", 1044), ("$s45_argument", 1045), ("$s46_argument", 1046), ("$s47_argument", 1047), ("$s48_value", 1048), ("$s49_block", 1049), ("$s50_argument", 1050), ("$s51_argument", 1051), ("$s52_argument", 1052), ("$s53_value", 1053), ("$s54_value", 1054), ("$s55_value", 1055), ("$s56_block", 1056), ("$s57_argument", 1057), ("$s58_argument", 1058), ("$s59_value", 1059)]

def symbolId (text : List Char) : Option Nat := do
  let [stem, _] := List.splitOn '_' text | none
  let index ← named ['$', 's'] stem
  let entry ← symbols[index]?
  if entry.1.toList == text then some entry.2 else none

def varId (text : List Char) : Option Nat :=
  ((CounterValidation.varId text).filter (· < 100)).orElse (fun _ => symbolId text)
def functionId (text : List Char) : Option Nat :=
  ((CounterValidation.functionId text).filter (· < 1000)).orElse (fun _ => symbolId text)
def atom (text : List Char) : Option Atom :=
  if text == ['u','n','d','e','f','i','n','e','d'] then some .undef
  else (Atom.local <$> varId text).orElse (fun _ => Atom.lit <$> decimal text)
def expression : List (List Char) → Option Expr
  | [x] => Expr.atom <$> atom x
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Expr.field <$> varId v
  | [['{'], ['c', 'o', 'u', 'n', 't'], [':'], x, ['}']] => Expr.record <$> atom x
  | _ => none

def place : List (List Char) → Option Place
  | [v] => Place.local <$> varId v
  | [v, ['.'], ['c', 'o', 'u', 'n', 't']] => Place.field <$> varId v
  | _ => none

def target (text : List Char) : Option Target :=
  if text == "$s0_checkedAddU32".toList then some .add
  else if text == "$s4_checkedSubU32".toList then some .sub
  else Target.fn <$> functionId text

def assignment (lhs rhs : List (List Char)) : Option Stmt := do
  let dest ← place lhs
  match rhs with
  | callee :: ['('] :: args =>
      let .local id := dest | none
      if args.getLast? != some [')'] then none
      else return .call id (← target callee) (← commaList atom args.dropLast)
  | [left, ['<'], right] => do
      let .local id := dest | none
      return .call id .lt [← atom left, ← atom right]
  | [left, ['>'], right] => do
      let .local id := dest | none
      return .call id .gt [← atom left, ← atom right]
  | _ => return .assign dest (← expression rhs)

def simple (tokens : List (List Char)) : Option (List Stmt) := do
  match tokens with
  | ['r','e','t','u','r','n'] :: callee :: ['('] :: args =>
      if args.drop (args.length - 2) != [[')'], [';']] then none else
      return [.call 999 (← target callee) (← commaList atom (args.take (args.length - 2))), .ret (.local 999)]
  | ['c','o','n','s','t'] :: rest =>
      if rest.getLast? != some [';'] then none else
      match List.splitOn ['='] rest.dropLast with
      | [lhs, rhs] => return [← assignment lhs rhs]
      | _ => none
  | ['$', 'u', '3', '2'] :: ['('] :: v :: [[')'], [';']] => return [.checkU32 (← varId v)]
  | ['$', 'b', 'o', 'o', 'l'] :: ['('] :: v :: [[')'], [';']] => return [.checkBool (← varId v)]
  | [['r','e','t','u','r','n'], value, [';']] => return [.ret (← atom value)]
  | ['l','e','t'] :: rest =>
      if rest.getLast? != some [';'] then none else return [.declare (← commaList varId rest.dropLast)]
  | ts =>
      if ts.getLast? != some [';'] then none else
      match List.splitOn ['='] ts.dropLast with
      | [lhs, rhs] => return [← assignment lhs rhs]
      | _ => none

/- Each recursive parser consumes fuel and returns the entire unconsumed suffix.
No unknown statement, suffix, duplicate module or top-level effect is skipped. -/
def parseBlock : Nat → List (List (List Char)) → Option (List Stmt × List (List (List Char)))
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, line :: rest => do
      if line == [['}']] || line == [['}'], ['e', 'l', 's', 'e'], ['{']] then
        return ([], line :: rest)
      else
        let (statement, rest) ← match line with
          | [['i', 'f'], ['('], cond, [')'], ['{']] => do
              let (yes, middle) ← parseBlock fuel rest
              let [['}'], ['e', 'l', 's', 'e'], ['{']] :: middle := middle | none
              let (no, ending) ← parseBlock fuel middle
              let [['}']] :: ending := ending | none
              pure ([Stmt.branch (← varId cond) yes no], ending)
          | _ => pure (← simple line, rest)
        let (tail, rest) ← parseBlock fuel rest
        return (statement ++ tail, rest)

def parseFunctions : Nat → List (List (List Char)) → Option Module
  | 0, _ => none
  | fuel + 1, line :: rest => do
      match line with
      | [['e', 'x', 'p', 'o', 'r', 't'], ['{'], free, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e'], [','], mutable, ['a', 's'], ['u', 'p', 'd', 'a', 't', 'e', '_', 'm', 'u', 't'], ['}'], [';']] =>
          if rest.isEmpty then return ⟨[], ← functionId free, ← functionId mutable⟩ else none
      | ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n'] :: callee :: ['('] :: args =>
          if args.drop (args.length - 2) != [[')'], ['{']] then none else
          let params ← commaList varId (args.take (args.length - 2))
          let (body, rest) ← parseBlock (fuel + 1) rest
          let [['}']] :: rest := rest | none
          let tail ← parseFunctions fuel rest
          return { tail with functions := ⟨← functionId callee, params, body⟩ :: tail.functions }
      | _ => none
  | _ + 1, [] => none

def parseChars (chars : List Char) : Option Module := do
  let header := preamble.toList
  if chars.take header.length != header then none else
  let lines := (List.splitOn '\n' (chars.drop header.length)).map
    (fun line => lexLine line [] []) |>.filter (! ·.isEmpty)
  parseFunctions (lines.length + 1) lines

def parseModule (text : String) : Option Module := parseChars text.toList


def expected : Module :=
  { functions := [{ id := 1008,
                    params := [1009, 1010, 1011, 1012, 1013],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1014)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1009)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1015)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 1)),
                             CounterValidation.Stmt.call
                               1016
                               (CounterValidation.Target.add)
                               [CounterValidation.Atom.local 1014, CounterValidation.Atom.local 1015],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1017)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1016)),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 1017)] },
                  { id := 1018,
                    params := [1019, 1020, 1021, 1022, 1023],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1024)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1019)),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 1024)] },
                  { id := 1025,
                    params := [1026, 1027, 1028],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1029)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1026)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1030)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 10)),
                             CounterValidation.Stmt.call
                               1031
                               (CounterValidation.Target.lt)
                               [CounterValidation.Atom.local 1029, CounterValidation.Atom.local 1030],
                             CounterValidation.Stmt.branch
                               1031
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1008)
                                  [CounterValidation.Atom.local 1026,
                                   CounterValidation.Atom.local 1027,
                                   CounterValidation.Atom.local 1028,
                                   CounterValidation.Atom.local 1031,
                                   CounterValidation.Atom.local 1029],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1018)
                                  [CounterValidation.Atom.local 1026,
                                   CounterValidation.Atom.local 1027,
                                   CounterValidation.Atom.local 1028,
                                   CounterValidation.Atom.local 1031,
                                   CounterValidation.Atom.local 1029],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 1032,
                    params := [1033, 1034, 1035, 1036, 1037],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1038)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1033)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1039)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 1)),
                             CounterValidation.Stmt.call
                               1040
                               (CounterValidation.Target.sub)
                               [CounterValidation.Atom.local 1038, CounterValidation.Atom.local 1039],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1041)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1040)),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 1041)] },
                  { id := 1042,
                    params := [1043, 1044, 1045, 1046, 1047],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1048)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1043)),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 1048)] },
                  { id := 1049,
                    params := [1050, 1051, 1052],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1053)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1050)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1054)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 0)),
                             CounterValidation.Stmt.call
                               1055
                               (CounterValidation.Target.gt)
                               [CounterValidation.Atom.local 1053, CounterValidation.Atom.local 1054],
                             CounterValidation.Stmt.branch
                               1055
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1032)
                                  [CounterValidation.Atom.local 1050,
                                   CounterValidation.Atom.local 1051,
                                   CounterValidation.Atom.local 1052,
                                   CounterValidation.Atom.local 1055,
                                   CounterValidation.Atom.local 1053],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1042)
                                  [CounterValidation.Atom.local 1050,
                                   CounterValidation.Atom.local 1051,
                                   CounterValidation.Atom.local 1052,
                                   CounterValidation.Atom.local 1055,
                                   CounterValidation.Atom.local 1053],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 1056,
                    params := [1057, 1058],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 1059)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1058)),
                             CounterValidation.Stmt.branch
                               1059
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1025)
                                  [CounterValidation.Atom.local 1057,
                                   CounterValidation.Atom.local 1058,
                                   CounterValidation.Atom.local 1059],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 1049)
                                  [CounterValidation.Atom.local 1057,
                                   CounterValidation.Atom.local 1058,
                                   CounterValidation.Atom.local 1059],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 20,
                    params := [1, 2],
                    body := [CounterValidation.Stmt.checkU32 1,
                             CounterValidation.Stmt.checkBool 2,
                             CounterValidation.Stmt.call
                               999
                               (CounterValidation.Target.fn 1056)
                               [CounterValidation.Atom.local 1, CounterValidation.Atom.local 2],
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)] },
                  { id := 21,
                    params := [1, 2],
                    body := [CounterValidation.Stmt.checkU32 1,
                             CounterValidation.Stmt.checkBool 2,
                             CounterValidation.Stmt.declare [0, 3, 4, 5, 6, 7],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 4)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 1)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 3)
                               (CounterValidation.Expr.record (CounterValidation.Atom.local 4)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 6)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 3)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 7)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 2)),
                             CounterValidation.Stmt.call
                               5
                               (CounterValidation.Target.fn 27)
                               [CounterValidation.Atom.local 6, CounterValidation.Atom.local 7],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 0)
                               (CounterValidation.Expr.field 3),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 0)] },
                  { id := 27,
                    params := [1, 2],
                    body := [CounterValidation.Stmt.declare [0, 3, 4, 5],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 4)
                               (CounterValidation.Expr.field 1),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 5)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 2)),
                             CounterValidation.Stmt.call
                               3
                               (CounterValidation.Target.fn 20)
                               [CounterValidation.Atom.local 4, CounterValidation.Atom.local 5],
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.field 1)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.local 3)),
                             CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 0)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.undef)),
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 0)] }],
    update := 20,
    updateMut := 21 }

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def validates (text : String) : Bool := parseModule text == some expected

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem expected_update (count : U32) (increment : Bool) :
    run expected expected.update count increment =
      (do pure (.num (← CounterModel.update_count count increment))) := by
  have b0 : 0 ≤ UScalar.cMax .U32 := by decide
  have b1 : 1 ≤ UScalar.cMax .U32 := by decide
  have b10 : 10 ≤ UScalar.cMax .U32 := by decide
  cases increment <;>
    by_cases below : count.val < 10 <;>
    by_cases above : 0 < count.val <;>
    simp [run, expected, exec, prepare, put, evalAtom, evalExpr, write, primitive,
      CounterModel.update_count, b0, b1, b10,
      pure_tc_eq, bind_tc_eq, below, above]

theorem expected_update_mut (count : U32) (increment : Bool) :
    run expected expected.updateMut count increment =
      (do pure (.num (← CounterModel.update_mut count increment))) := by
  have b0 : 0 ≤ UScalar.cMax .U32 := by decide
  have b1 : 1 ≤ UScalar.cMax .U32 := by decide
  have b10 : 10 ≤ UScalar.cMax .U32 := by decide
  cases increment <;>
    by_cases below : count.val < 10 <;>
    by_cases above : 0 < count.val <;>
    simp [run, expected, exec, prepare, put, evalAtom, evalExpr, write, primitive,
      CounterModel.update_mut, CounterModel.Counter.update, CounterModel.update_count,
      b0, b1, b10, pure_tc_eq, bind_tc_eq, below, above]

def execute (text : String) (mutable : Bool) (count : U32) (increment : Bool) : Result Value :=
  match parseModule text with
  | none => .fail .undef
  | some m => run m (if mutable then m.updateMut else m.update) count increment

theorem certified_update (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) :
    execute text false count increment =
      (do pure (.num (← CounterModel.update_count count increment))) := by
  simpa [execute, parsed] using expected_update count increment

theorem certified_update_mut (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) :
    execute text true count increment =
      (do pure (.num (← CounterModel.update_mut count increment))) := by
  simpa [execute, parsed] using expected_update_mut count increment

theorem certified_bounded (text : String) (parsed : parseModule text = some expected)
    (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    execute text true count increment ⦃ value => ∃ n : U32,
      value = Value.num n ∧ n.val ≤ 10 ⦄ := by
  rw [certified_update_mut text parsed]
  step with _root_.update_mut_bounded
  simp_all

end CoreCounterValidation

#print axioms CoreCounterValidation.expected_update
#print axioms CoreCounterValidation.expected_update_mut
#print axioms CoreCounterValidation.certified_bounded
