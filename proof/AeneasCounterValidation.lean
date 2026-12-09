import ScalarCounterSyntax
set_option Aeneas.customDoElab false
set_option maxRecDepth 32768
namespace AeneasCounterValidation
open Aeneas Aeneas.Std CounterValidation
def preamble : String := "function $s0_checkU32($s1_value) {\n\tif (Number.isInteger($s1_value)) {\n\t\tif ($s1_value < 0) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t\tif ($s1_value > 0xffffffff) {\n\t\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t\t}\n\t} else {\n\t\tthrow new RangeError(\"Expected a Rust u32\");\n\t}\n}\nfunction $s2_checkBool($s3_value) {\n\tif (typeof $s3_value !== \"boolean\") {\n\t\tthrow new TypeError(\"Expected a Rust bool\");\n\t}\n}\nfunction $s4_checkedAddU32($s5_left, $s6_right) {\n\tconst $s7_sum = $s5_left + $s6_right;\n\tif ($s7_sum > 0xffffffff) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s7_sum;\n}\nfunction $s8_checkedSubU32($s9_left, $s10_right) {\n\tconst $s11_sum = $s9_left - $s10_right;\n\tif ($s11_sum < 0) {\n\t\tthrow new Error(\"Rust panic\");\n\t} else {}\n\treturn $s11_sum;\n}\n"

def symbols : List (String × Nat) := [("$s0_checkU32", 0), ("$s1_value", 1), ("$s2_checkBool", 2), ("$s3_value", 3), ("$s4_checkedAddU32", 4), ("$s5_left", 5), ("$s6_right", 6), ("$s7_sum", 7), ("$s8_checkedSubU32", 8), ("$s9_left", 9), ("$s10_right", 10), ("$s11_sum", 11), ("$s12_block", 12), ("$s13_argument", 13), ("$s14_argument", 14), ("$s15_block", 15), ("$s16_argument", 16), ("$s17_argument", 17), ("$s18_value", 18), ("$s19_value", 19), ("$s20_block", 20), ("$s21_argument", 21), ("$s22_argument", 22), ("$s23_value", 23), ("$s24_value", 24), ("$s25_block", 25), ("$s26_argument", 26), ("$s27_argument", 27), ("$s28_block", 28), ("$s29_argument", 29), ("$s30_argument", 30), ("$s31_value", 31), ("$s32_value", 32), ("$s33_block", 33), ("$s34_argument", 34), ("$s35_argument", 35), ("$s36_value", 36), ("$s37_value", 37), ("$s38_block", 38), ("$s39_argument", 39), ("$s40_argument", 40), ("$s41_entry", 41), ("$s42_argument", 42), ("$s43_argument", 43), ("$s44_entry", 44), ("$s45_argument", 45), ("$s46_argument", 46)]
def headerChars : List Char := ['f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 'N', 'u', 'm', 'b', 'e', 'r', '.', 'i', 's', 'I', 'n', 't', 'e', 'g', 'e', 'r', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ')', ')', ' ', '{', '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '"', ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '"', ')', ';', '\n', '\t', '\t', '}', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'R', 'a', 'n', 'g', 'e', 'E', 'r', 'r', 'o', 'r', '(', '"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'u', '3', '2', '"', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l', '(', '$', 's', '3', '_', 'v', 'a', 'l', 'u', 'e', ')', ' ', '{', '\n', '\t', 'i', 'f', ' ', '(', 't', 'y', 'p', 'e', 'o', 'f', ' ', '$', 's', '3', '_', 'v', 'a', 'l', 'u', 'e', ' ', '!', '=', '=', ' ', '"', 'b', 'o', 'o', 'l', 'e', 'a', 'n', '"', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'T', 'y', 'p', 'e', 'E', 'r', 'r', 'o', 'r', '(', '"', 'E', 'x', 'p', 'e', 'c', 't', 'e', 'd', ' ', 'a', ' ', 'R', 'u', 's', 't', ' ', 'b', 'o', 'o', 'l', '"', ')', ';', '\n', '\t', '}', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2', '(', '$', 's', '5', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '6', '_', 'r', 'i', 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '7', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's', '5', '_', 'l', 'e', 'f', 't', ' ', '+', ' ', '$', 's', '6', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '7', '_', 's', 'u', 'm', ' ', '>', ' ', '0', 'x', 'f', 'f', 'f', 'f', 'f', 'f', 'f', 'f', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '7', '_', 's', 'u', 'm', ';', '\n', '}', '\n', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ', '$', 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2', '(', '$', 's', '9', '_', 'l', 'e', 'f', 't', ',', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ')', ' ', '{', '\n', '\t', 'c', 'o', 'n', 's', 't', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '=', ' ', '$', 's', '9', '_', 'l', 'e', 'f', 't', ' ', '-', ' ', '$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't', ';', '\n', '\t', 'i', 'f', ' ', '(', '$', 's', '1', '1', '_', 's', 'u', 'm', ' ', '<', ' ', '0', ')', ' ', '{', '\n', '\t', '\t', 't', 'h', 'r', 'o', 'w', ' ', 'n', 'e', 'w', ' ', 'E', 'r', 'r', 'o', 'r', '(', '"', 'R', 'u', 's', 't', ' ', 'p', 'a', 'n', 'i', 'c', '"', ')', ';', '\n', '\t', '}', ' ', 'e', 'l', 's', 'e', ' ', '{', '}', '\n', '\t', 'r', 'e', 't', 'u', 'r', 'n', ' ', '$', 's', '1', '1', '_', 's', 'u', 'm', ';', '\n', '}', '\n']
def symbolChars : List (List Char × Nat) := [(['$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2'], 0), (['$', 's', '1', '_', 'v', 'a', 'l', 'u', 'e'], 1), (['$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l'], 2), (['$', 's', '3', '_', 'v', 'a', 'l', 'u', 'e'], 3), (['$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2'], 4), (['$', 's', '5', '_', 'l', 'e', 'f', 't'], 5), (['$', 's', '6', '_', 'r', 'i', 'g', 'h', 't'], 6), (['$', 's', '7', '_', 's', 'u', 'm'], 7), (['$', 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2'], 8), (['$', 's', '9', '_', 'l', 'e', 'f', 't'], 9), (['$', 's', '1', '0', '_', 'r', 'i', 'g', 'h', 't'], 10), (['$', 's', '1', '1', '_', 's', 'u', 'm'], 11), (['$', 's', '1', '2', '_', 'b', 'l', 'o', 'c', 'k'], 12), (['$', 's', '1', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 13), (['$', 's', '1', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 14), (['$', 's', '1', '5', '_', 'b', 'l', 'o', 'c', 'k'], 15), (['$', 's', '1', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 16), (['$', 's', '1', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 17), (['$', 's', '1', '8', '_', 'v', 'a', 'l', 'u', 'e'], 18), (['$', 's', '1', '9', '_', 'v', 'a', 'l', 'u', 'e'], 19), (['$', 's', '2', '0', '_', 'b', 'l', 'o', 'c', 'k'], 20), (['$', 's', '2', '1', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 21), (['$', 's', '2', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 22), (['$', 's', '2', '3', '_', 'v', 'a', 'l', 'u', 'e'], 23), (['$', 's', '2', '4', '_', 'v', 'a', 'l', 'u', 'e'], 24), (['$', 's', '2', '5', '_', 'b', 'l', 'o', 'c', 'k'], 25), (['$', 's', '2', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 26), (['$', 's', '2', '7', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 27), (['$', 's', '2', '8', '_', 'b', 'l', 'o', 'c', 'k'], 28), (['$', 's', '2', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 29), (['$', 's', '3', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 30), (['$', 's', '3', '1', '_', 'v', 'a', 'l', 'u', 'e'], 31), (['$', 's', '3', '2', '_', 'v', 'a', 'l', 'u', 'e'], 32), (['$', 's', '3', '3', '_', 'b', 'l', 'o', 'c', 'k'], 33), (['$', 's', '3', '4', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 34), (['$', 's', '3', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 35), (['$', 's', '3', '6', '_', 'v', 'a', 'l', 'u', 'e'], 36), (['$', 's', '3', '7', '_', 'v', 'a', 'l', 'u', 'e'], 37), (['$', 's', '3', '8', '_', 'b', 'l', 'o', 'c', 'k'], 38), (['$', 's', '3', '9', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 39), (['$', 's', '4', '0', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 40), (['$', 's', '4', '1', '_', 'e', 'n', 't', 'r', 'y'], 41), (['$', 's', '4', '2', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 42), (['$', 's', '4', '3', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 43), (['$', 's', '4', '4', '_', 'e', 'n', 't', 'r', 'y'], 44), (['$', 's', '4', '5', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 45), (['$', 's', '4', '6', '_', 'a', 'r', 'g', 'u', 'm', 'e', 'n', 't'], 46)]
theorem header_matches : String.ofList headerChars = preamble := by rfl
theorem symbols_match : symbolChars.map (fun entry => (String.ofList entry.1, entry.2)) = symbols := by rfl
def profile : ScalarCounterSyntax.Profile := {preamble := headerChars, symbols := symbolChars, legacyNames := false, addName := ['$', 's', '4', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'A', 'd', 'd', 'U', '3', '2'], subName := ['$', 's', '8', '_', 'c', 'h', 'e', 'c', 'k', 'e', 'd', 'S', 'u', 'b', 'U', '3', '2'], u32Name := ['$', 's', '0', '_', 'c', 'h', 'e', 'c', 'k', 'U', '3', '2'], boolName := ['$', 's', '2', '_', 'c', 'h', 'e', 'c', 'k', 'B', 'o', 'o', 'l']}
def parseChars := ScalarCounterSyntax.parseChars profile
def parseModule := ScalarCounterSyntax.parseModule profile
def expected : Module :=
  { functions := [{ id := 12,
                    params := [13, 14],
                    body := [CounterValidation.Stmt.ret (CounterValidation.Atom.local 13)] },
                  { id := 15,
                    params := [16, 17],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 18)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 1)),
                             CounterValidation.Stmt.call
                               19
                               (CounterValidation.Target.sub)
                               [CounterValidation.Atom.local 16, CounterValidation.Atom.local 18],
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 19)] },
                  { id := 20,
                    params := [21, 22],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 23)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 0)),
                             CounterValidation.Stmt.call
                               24
                               (CounterValidation.Target.gt)
                               [CounterValidation.Atom.local 21, CounterValidation.Atom.local 23],
                             CounterValidation.Stmt.branch
                               24
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 15)
                                  [CounterValidation.Atom.local 21, CounterValidation.Atom.local 22],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 12)
                                  [CounterValidation.Atom.local 21, CounterValidation.Atom.local 22],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 25,
                    params := [26, 27],
                    body := [CounterValidation.Stmt.ret (CounterValidation.Atom.local 26)] },
                  { id := 28,
                    params := [29, 30],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 31)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 1)),
                             CounterValidation.Stmt.call
                               32
                               (CounterValidation.Target.add)
                               [CounterValidation.Atom.local 29, CounterValidation.Atom.local 31],
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 32)] },
                  { id := 33,
                    params := [34, 35],
                    body := [CounterValidation.Stmt.assign
                               (CounterValidation.Place.local 36)
                               (CounterValidation.Expr.atom (CounterValidation.Atom.lit 10)),
                             CounterValidation.Stmt.call
                               37
                               (CounterValidation.Target.lt)
                               [CounterValidation.Atom.local 34, CounterValidation.Atom.local 36],
                             CounterValidation.Stmt.branch
                               37
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 28)
                                  [CounterValidation.Atom.local 34, CounterValidation.Atom.local 35],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 25)
                                  [CounterValidation.Atom.local 34, CounterValidation.Atom.local 35],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 38,
                    params := [39, 40],
                    body := [CounterValidation.Stmt.branch
                               40
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 33)
                                  [CounterValidation.Atom.local 39, CounterValidation.Atom.local 40],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]
                               [CounterValidation.Stmt.call
                                  999
                                  (CounterValidation.Target.fn 20)
                                  [CounterValidation.Atom.local 39, CounterValidation.Atom.local 40],
                                CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)]] },
                  { id := 41,
                    params := [42, 43],
                    body := [CounterValidation.Stmt.checkU32 42,
                             CounterValidation.Stmt.checkBool 43,
                             CounterValidation.Stmt.call
                               999
                               (CounterValidation.Target.fn 38)
                               [CounterValidation.Atom.local 42, CounterValidation.Atom.local 43],
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)] },
                  { id := 44,
                    params := [45, 46],
                    body := [CounterValidation.Stmt.checkU32 45,
                             CounterValidation.Stmt.checkBool 46,
                             CounterValidation.Stmt.call
                               999
                               (CounterValidation.Target.fn 38)
                               [CounterValidation.Atom.local 45, CounterValidation.Atom.local 46],
                             CounterValidation.Stmt.ret (CounterValidation.Atom.local 999)] }],
    update := 41,
    updateMut := 44 }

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

end AeneasCounterValidation

#print axioms AeneasCounterValidation.expected_update
#print axioms AeneasCounterValidation.expected_update_mut
#print axioms AeneasCounterValidation.certified_bounded
