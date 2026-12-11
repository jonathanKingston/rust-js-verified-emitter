import LoopEvidence

set_option Aeneas.customDoElab false
open Aeneas.Std AeneasScalar AeneasCallsArtifact

private def savedRows : alloc.vec.Vec LoopCodecSource.Row :=
  alloc.vec.Vec.from [⟨0#u32, true⟩, ⟨4294967295#u32, false⟩] (by scalar_tac)

private def fallback : LoopCodecSource.Model :=
  ⟨alloc.vec.Vec.new LoopCodecSource.Row, 1#u32, .Pending⟩

private def current (nextId : U32) : LoopCodecSource.Model :=
  ⟨savedRows, nextId, .Finished⟩

theorem row_layout_roundtrip :
    loopDecode1 (.record 0 [
      .vector (.record 1) [.record 1 [.uint 0#u32, .boolean true], .record 1 [.uint 4294967295#u32, .boolean false]],
      .uint 41#u32, .enumeration 0 4294967295#u32]) = some (current 41#u32) := by
  have encoded := loopDecode1_roundtrip (current 41#u32)
  have tag : U32.ofNatCore 4294967295 (by decide) = 4294967295#u32 := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  simpa [current, savedRows, encodeRecord0, encodeRecord1, encodeVector, enum_observe0_1, tag] using encoded

theorem wrong_result_record_layout_refuses :
    loopDecode1 (.record 1 [.vector (.record 1) [], .uint 7#u32, .enumeration 0 7#u32]) = none := rfl

theorem malformed_later_row_refuses :
    loopDecode1 (.record 0 [
      .vector (.record 1) [.record 1 [.uint 1#u32, .boolean true], .record 1 [.uint 2#u32]],
      .uint 7#u32, .enumeration 0 7#u32]) = none := rfl

theorem unknown_enum_tag_refuses :
    loopDecode1 (.record 0 [.vector (.record 1) [], .uint 7#u32, .enumeration 0 8#u32]) = none := by
  simp [loopDecode1, decodePrivateVectorRecord1, AeneasPrivateDecoders.decodeVector]
  rfl

theorem wrong_enum_layout_refuses :
    loopDecode1 (.record 0 [.vector (.record 1) [], .uint 7#u32, .enumeration 9 7#u32]) = none := by
  simp [loopDecode1, decodePrivateVectorRecord1, AeneasPrivateDecoders.decodeVector]
  rfl

theorem completion_keeps_the_current_value :
    evalCalls calls [encodeRecord0 fallback, encodeRecord0 (current 4294967295#u32), .uint 0#u32, .uint 0#u32]
      [] program0 = .ok (encodeRecord0 (current 4294967295#u32)) := by
  rw [source_eq0, LoopCodecSource.advance.eq_def, LoopCodecSource.advance_loop.eq_def, loop.eq_def]
  simp [LoopCodecSource.advance_loop.body, bind_tc_eq, bind_ok, pure_tc_eq]

theorem arithmetic_failure_precedes_completion :
    evalCalls calls [encodeRecord0 fallback, encodeRecord0 (current 4294967295#u32), .uint 1#u32, .uint 0#u32]
      [] program0 = .fail .integerOverflow := by
  rw [source_eq0, LoopCodecSource.advance.eq_def, LoopCodecSource.advance_loop.eq_def, loop.eq_def]
  have overflow : (4294967295#u32 + 1#u32) = Result.fail .integerOverflow := rfl
  simp [LoopCodecSource.advance_loop.body, current, overflow, bind_tc_eq, bind_fail]

#print axioms row_layout_roundtrip
#print axioms wrong_result_record_layout_refuses
#print axioms malformed_later_row_refuses
#print axioms unknown_enum_tag_refuses
#print axioms wrong_enum_layout_refuses
#print axioms completion_keeps_the_current_value
#print axioms arithmetic_failure_precedes_completion
