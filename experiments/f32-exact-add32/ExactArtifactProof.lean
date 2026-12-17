import Add32Fragment
open Vetch.Add32Fragment
set_option maxRecDepth 3300
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace Vetch.ExactArtifact
theorem split_chunk (a b rev : List Char) (clean : '\n' ∉ a) :
    splitLines (a ++ '\n'::b) rev = (rev.reverse++a) :: splitLines b [] := by
  induction a generalizing rev with
  | nil => simp [splitLines]
  | cons c cs ih =>
    have h : c ≠ '\n' := by
      intro eq
      apply clean
      rw [eq]
      simp
    have rest : '\n' ∉ cs := fun bad => clean (List.mem_cons_of_mem c bad)
    simp only [List.cons_append, splitLines, ite_eq_right h]
    rw [ih (c::rev) rest, List.reverse_cons, List.append_assoc]
    rfl
theorem raw_chunks : exact = ("// Generated from Charon LLBC.\n" ++ "function $guard_f32(value) {\n" ++ "  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {\n" ++ "    throw new TypeError(\"Expected an f32 Number\");\n" ++ "  }\n" ++ "}\n" ++ "\n" ++ "function $f20(v1, v2) {\n" ++ "  $guard_f32(v1);\n" ++ "  $guard_f32(v2);\n" ++ "  let v0, v3, v4;\n" ++ "  v3 = v1;\n" ++ "  v4 = v2;\n" ++ "  v0 = Math.fround(v3 + v4);\n" ++ "  return v0;\n" ++ "}\n" ++ "\n" ++ "export { $f20 as add32 };\n") := by decide
theorem line0 : ("// Generated from Charon LLBC.\n" : String).toList = ("// Generated from Charon LLBC." : String).toList ++ ['\n'] := by decide
theorem noLF0 : '\n' ∉ ("// Generated from Charon LLBC." : String).toList := by decide
theorem trim0 : String.ofList ((("// Generated from Charon LLBC." : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "// Generated from Charon LLBC." := by decide
theorem chunk0 (tail : List Char) : splitLines (("// Generated from Charon LLBC.\n" : String).toList++tail) [] = ("// Generated from Charon LLBC." : String).toList :: splitLines tail [] := by
  rw [line0, List.append_assoc]; exact split_chunk _ _ _ noLF0
theorem line1 : ("function $guard_f32(value) {\n" : String).toList = ("function $guard_f32(value) {" : String).toList ++ ['\n'] := by decide
theorem noLF1 : '\n' ∉ ("function $guard_f32(value) {" : String).toList := by decide
theorem trim1 : String.ofList ((("function $guard_f32(value) {" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "function $guard_f32(value) {" := by decide
theorem chunk1 (tail : List Char) : splitLines (("function $guard_f32(value) {\n" : String).toList++tail) [] = ("function $guard_f32(value) {" : String).toList :: splitLines tail [] := by
  rw [line1, List.append_assoc]; exact split_chunk _ _ _ noLF1
theorem line2 : ("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {\n" : String).toList = ("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {" : String).toList ++ ['\n'] := by decide
theorem noLF2 : '\n' ∉ ("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {" : String).toList := by decide
theorem trim2 : String.ofList ((("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {" := by decide
theorem chunk2 (tail : List Char) : splitLines (("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {\n" : String).toList++tail) [] = ("  if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {" : String).toList :: splitLines tail [] := by
  rw [line2, List.append_assoc]; exact split_chunk _ _ _ noLF2
theorem line3 : ("    throw new TypeError(\"Expected an f32 Number\");\n" : String).toList = ("    throw new TypeError(\"Expected an f32 Number\");" : String).toList ++ ['\n'] := by decide
theorem noLF3 : '\n' ∉ ("    throw new TypeError(\"Expected an f32 Number\");" : String).toList := by decide
theorem trim3 : String.ofList ((("    throw new TypeError(\"Expected an f32 Number\");" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "throw new TypeError(\"Expected an f32 Number\");" := by decide
theorem chunk3 (tail : List Char) : splitLines (("    throw new TypeError(\"Expected an f32 Number\");\n" : String).toList++tail) [] = ("    throw new TypeError(\"Expected an f32 Number\");" : String).toList :: splitLines tail [] := by
  rw [line3, List.append_assoc]; exact split_chunk _ _ _ noLF3
theorem line4 : ("  }\n" : String).toList = ("  }" : String).toList ++ ['\n'] := by decide
theorem noLF4 : '\n' ∉ ("  }" : String).toList := by decide
theorem trim4 : String.ofList ((("  }" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "}" := by decide
theorem chunk4 (tail : List Char) : splitLines (("  }\n" : String).toList++tail) [] = ("  }" : String).toList :: splitLines tail [] := by
  rw [line4, List.append_assoc]; exact split_chunk _ _ _ noLF4
theorem line5 : ("}\n" : String).toList = ("}" : String).toList ++ ['\n'] := by decide
theorem noLF5 : '\n' ∉ ("}" : String).toList := by decide
theorem trim5 : String.ofList ((("}" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "}" := by decide
theorem chunk5 (tail : List Char) : splitLines (("}\n" : String).toList++tail) [] = ("}" : String).toList :: splitLines tail [] := by
  rw [line5, List.append_assoc]; exact split_chunk _ _ _ noLF5
theorem line6 : ("\n" : String).toList = ("" : String).toList ++ ['\n'] := by decide
theorem noLF6 : '\n' ∉ ("" : String).toList := by decide
theorem trim6 : String.ofList ((("" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "" := by decide
theorem chunk6 (tail : List Char) : splitLines (("\n" : String).toList++tail) [] = ("" : String).toList :: splitLines tail [] := by
  rw [line6, List.append_assoc]; exact split_chunk _ _ _ noLF6
theorem line7 : ("function $f20(v1, v2) {\n" : String).toList = ("function $f20(v1, v2) {" : String).toList ++ ['\n'] := by decide
theorem noLF7 : '\n' ∉ ("function $f20(v1, v2) {" : String).toList := by decide
theorem trim7 : String.ofList ((("function $f20(v1, v2) {" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "function $f20(v1, v2) {" := by decide
theorem chunk7 (tail : List Char) : splitLines (("function $f20(v1, v2) {\n" : String).toList++tail) [] = ("function $f20(v1, v2) {" : String).toList :: splitLines tail [] := by
  rw [line7, List.append_assoc]; exact split_chunk _ _ _ noLF7
theorem line8 : ("  $guard_f32(v1);\n" : String).toList = ("  $guard_f32(v1);" : String).toList ++ ['\n'] := by decide
theorem noLF8 : '\n' ∉ ("  $guard_f32(v1);" : String).toList := by decide
theorem trim8 : String.ofList ((("  $guard_f32(v1);" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "$guard_f32(v1);" := by decide
theorem chunk8 (tail : List Char) : splitLines (("  $guard_f32(v1);\n" : String).toList++tail) [] = ("  $guard_f32(v1);" : String).toList :: splitLines tail [] := by
  rw [line8, List.append_assoc]; exact split_chunk _ _ _ noLF8
theorem line9 : ("  $guard_f32(v2);\n" : String).toList = ("  $guard_f32(v2);" : String).toList ++ ['\n'] := by decide
theorem noLF9 : '\n' ∉ ("  $guard_f32(v2);" : String).toList := by decide
theorem trim9 : String.ofList ((("  $guard_f32(v2);" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "$guard_f32(v2);" := by decide
theorem chunk9 (tail : List Char) : splitLines (("  $guard_f32(v2);\n" : String).toList++tail) [] = ("  $guard_f32(v2);" : String).toList :: splitLines tail [] := by
  rw [line9, List.append_assoc]; exact split_chunk _ _ _ noLF9
theorem line10 : ("  let v0, v3, v4;\n" : String).toList = ("  let v0, v3, v4;" : String).toList ++ ['\n'] := by decide
theorem noLF10 : '\n' ∉ ("  let v0, v3, v4;" : String).toList := by decide
theorem trim10 : String.ofList ((("  let v0, v3, v4;" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "let v0, v3, v4;" := by decide
theorem chunk10 (tail : List Char) : splitLines (("  let v0, v3, v4;\n" : String).toList++tail) [] = ("  let v0, v3, v4;" : String).toList :: splitLines tail [] := by
  rw [line10, List.append_assoc]; exact split_chunk _ _ _ noLF10
theorem line11 : ("  v3 = v1;\n" : String).toList = ("  v3 = v1;" : String).toList ++ ['\n'] := by decide
theorem noLF11 : '\n' ∉ ("  v3 = v1;" : String).toList := by decide
theorem trim11 : String.ofList ((("  v3 = v1;" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "v3 = v1;" := by decide
theorem chunk11 (tail : List Char) : splitLines (("  v3 = v1;\n" : String).toList++tail) [] = ("  v3 = v1;" : String).toList :: splitLines tail [] := by
  rw [line11, List.append_assoc]; exact split_chunk _ _ _ noLF11
theorem line12 : ("  v4 = v2;\n" : String).toList = ("  v4 = v2;" : String).toList ++ ['\n'] := by decide
theorem noLF12 : '\n' ∉ ("  v4 = v2;" : String).toList := by decide
theorem trim12 : String.ofList ((("  v4 = v2;" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "v4 = v2;" := by decide
theorem chunk12 (tail : List Char) : splitLines (("  v4 = v2;\n" : String).toList++tail) [] = ("  v4 = v2;" : String).toList :: splitLines tail [] := by
  rw [line12, List.append_assoc]; exact split_chunk _ _ _ noLF12
theorem line13 : ("  v0 = Math.fround(v3 + v4);\n" : String).toList = ("  v0 = Math.fround(v3 + v4);" : String).toList ++ ['\n'] := by decide
theorem noLF13 : '\n' ∉ ("  v0 = Math.fround(v3 + v4);" : String).toList := by decide
theorem trim13 : String.ofList ((("  v0 = Math.fround(v3 + v4);" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "v0 = Math.fround(v3 + v4);" := by decide
theorem chunk13 (tail : List Char) : splitLines (("  v0 = Math.fround(v3 + v4);\n" : String).toList++tail) [] = ("  v0 = Math.fround(v3 + v4);" : String).toList :: splitLines tail [] := by
  rw [line13, List.append_assoc]; exact split_chunk _ _ _ noLF13
theorem line14 : ("  return v0;\n" : String).toList = ("  return v0;" : String).toList ++ ['\n'] := by decide
theorem noLF14 : '\n' ∉ ("  return v0;" : String).toList := by decide
theorem trim14 : String.ofList ((("  return v0;" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "return v0;" := by decide
theorem chunk14 (tail : List Char) : splitLines (("  return v0;\n" : String).toList++tail) [] = ("  return v0;" : String).toList :: splitLines tail [] := by
  rw [line14, List.append_assoc]; exact split_chunk _ _ _ noLF14
theorem line15 : ("export { $f20 as add32 };\n" : String).toList = ("export { $f20 as add32 };" : String).toList ++ ['\n'] := by decide
theorem noLF15 : '\n' ∉ ("export { $f20 as add32 };" : String).toList := by decide
theorem trim15 : String.ofList ((("export { $f20 as add32 };" : String).toList.dropWhile horizontal).reverse.dropWhile horizontal).reverse = "export { $f20 as add32 };" := by decide
theorem chunk15 (tail : List Char) : splitLines (("export { $f20 as add32 };\n" : String).toList++tail) [] = ("export { $f20 as add32 };" : String).toList :: splitLines tail [] := by
  rw [line15, List.append_assoc]; exact split_chunk _ _ _ noLF15
theorem exact_lines : sourceLines exact = ["// Generated from Charon LLBC.", "function $guard_f32(value) {", "if (typeof value !== \"number\" || !Object.is(value, Math.fround(value))) {", "throw new TypeError(\"Expected an f32 Number\");", "}", "}", "function $f20(v1, v2) {", "$guard_f32(v1);", "$guard_f32(v2);", "let v0, v3, v4;", "v3 = v1;", "v4 = v2;", "v0 = Math.fround(v3 + v4);", "return v0;", "}", "export { $f20 as add32 };"] := by
  unfold sourceLines
  rw [raw_chunks]
  simp only [String.toList_append, List.append_assoc]
  simp only [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, splitLines]
  simp only [List.map_cons, List.map_nil, trim0, trim1, trim2, trim3, trim4, trim5, trim6, trim7, trim8, trim9, trim10, trim11, trim12, trim13, trim14, trim15]
  rfl
theorem exact_recognized : check exact = some guardedAdd := by
  simp only [check, parse, exact_lines, parseGuardCall, parseSum]
  rfl
#print axioms exact_recognized
end Vetch.ExactArtifact
