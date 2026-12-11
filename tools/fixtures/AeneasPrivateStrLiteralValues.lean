import LiteralEvidence

open Aeneas.Std AeneasScalar AeneasCallsArtifact

private def spelling : String := "hé\"\\\x00🙂"

theorem literal_bytes_are_exact :
    spelling.toByteArray.toList.map UInt8.toNat = [104, 195, 169, 34, 92, 0, 240, 159, 153, 130] := by
  decide +kernel

theorem literal_decodes_without_replacement :
    AeneasBorrowedText.decode (toStr "hé\"\\\x00🙂") = some spelling := by
  decide +kernel

private theorem empty_str_has_no_bytes : (Slice.val (toStr "")).isEmpty = true := by
  decide +kernel

theorem empty_literal_is_empty :
    evalCalls calls [] [] program1 = .ok (.boolean true) := by
  rw [source_eq1]
  simp only [LiteralSource.empty_literal, LiteralSource.pass, bind_tc_eq, bind_ok,
    core.str.Str.is_empty, AeneasBorrowedText.isEmpty, pure_tc_eq, empty_str_has_no_bytes]

theorem string_result_is_exact :
    evalCalls calls [] [] program0 = .ok (.string spelling) := by
  rw [source_eq0]
  simp only [LiteralSource.borrowed_literal, LiteralSource.pass, bind_tc_eq, bind_ok, pure_tc_eq,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from, AeneasBorrowedText.toOwned,
    literal_decodes_without_replacement]

#print axioms literal_bytes_are_exact
#print axioms literal_decodes_without_replacement
#print axioms empty_literal_is_empty
#print axioms string_result_is_exact
